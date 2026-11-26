#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#import <CommonCrypto/CommonDigest.h>
#include <dispatch/dispatch.h>
#include <errno.h>
#include <inttypes.h>
#include <sys/stat.h>
#include <sys/sysctl.h>
#include <unistd.h>

// Exceptions leave the candidate output unpublished and run the cleanup in main.
static void fail(NSString *message) __attribute__((noreturn));
static void fail(NSString *message) {
    @throw [NSException exceptionWithName:@"MetalProbe" reason:message userInfo:nil];
}
static void failIO(const char *op) {
    fail([NSString stringWithFormat:@"%s: %s", op, strerror(errno)]);
}
static double now(void) { return NSProcessInfo.processInfo.systemUptime; }

static BOOL criticalPressure(void) {
    int level = 0;
    size_t length = sizeof(level);
    return sysctlbyname("kern.memorystatus_vm_pressure_level", &level, &length, NULL, 0) == 0
        && (level & DISPATCH_MEMORYPRESSURE_CRITICAL) != 0;
}

static uint64_t number(const char *value) {
    char *end;
    errno = 0;
    uint64_t n = strtoull(value, &end, 10);
    if (errno || value[0] < '0' || value[0] > '9' || *end) {
        fail([NSString stringWithFormat:@"invalid integer: %s", value]);
    }
    return n;
}

static void generate(uint8_t *input, size_t n, uint64_t offset) {
    // Different records across the whole stream, independent of chunk size.
    for (size_t i = 0; i < n; i++) {
        uint64_t x = offset + i;
        for (size_t word = 0; word < 8; word++) {
            x += UINT64_C(0x9e3779b97f4a7c15);
            uint64_t y = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
            y = (y ^ (y >> 27)) * UINT64_C(0x94d049bb133111eb);
            y ^= y >> 31;
            memcpy(input + 64*i + 8*word, &y, 8);
        }
    }
}

static void cpuHashes(const uint8_t *input, uint8_t *digests, size_t count) {
    dispatch_apply((count + 255)/256, dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0),
                   ^(size_t group) {
        size_t end = MIN((group+1)*256, count);
        for (size_t i = group*256; i < end; ++i)
            CC_SHA256(input + 64*i, 64, digests + 32*i);
    });
}

@interface Engine : NSObject
@property(nonatomic, strong) id<MTLDevice> device;
@property(nonatomic, strong) id<MTLComputePipelineState> pipeline;
@property(nonatomic, strong) id<MTLCommandQueue> queue;
@property(nonatomic, strong) id<MTLBuffer> input;
@property(nonatomic, strong) id<MTLBuffer> output;
@end
@implementation Engine
@end

static NSString *prepare(Engine *engine, NSString *shader, size_t *rows) {
    engine.device = MTLCreateSystemDefaultDevice();
    if (!engine.device) return @"Metal device unavailable";
    NSError *error = nil;
    NSString *source = [NSString stringWithContentsOfFile:shader encoding:NSUTF8StringEncoding error:&error];
    if (!source) return error.localizedDescription;
    id<MTLLibrary> library = [engine.device newLibraryWithSource:source options:nil error:&error];
    if (!library) return error.localizedDescription ?: @"could not load shader library";
    id<MTLFunction> function = [library newFunctionWithName:@"sha256_parents"];
    if (!function) return @"shader function missing";
    engine.pipeline = [engine.device newComputePipelineStateWithFunction:function error:&error];
    if (!engine.pipeline) return error.localizedDescription ?: @"pipeline unavailable";
    engine.queue = [engine.device newCommandQueue];
    if (!engine.queue) return @"Metal queue unavailable";
    uint64_t recommended = engine.device.recommendedMaxWorkingSetSize;
    uint64_t allocated = engine.device.currentAllocatedSize;
    uint64_t headroom = recommended > allocated ? recommended - allocated : 0;
    *rows = MIN(*rows, MIN(engine.device.maxBufferLength/64, headroom/96));
    if (!*rows) return @"insufficient GPU working-set headroom";
    engine.input = [engine.device newBufferWithLength:*rows*64 options:MTLResourceStorageModeShared];
    engine.output = [engine.device newBufferWithLength:*rows*32 options:MTLResourceStorageModeShared];
    if (!engine.input || !engine.output) return @"shared-buffer allocation failed";
    return nil;
}

static NSString *dispatchHashes(Engine *engine, size_t count) {
    id<MTLCommandBuffer> command = [engine.queue commandBuffer];
    id<MTLComputeCommandEncoder> encoder = [command computeCommandEncoder];
    if (!encoder) return @"could not create command encoder";
    [encoder setComputePipelineState:engine.pipeline];
    [encoder setBuffer:engine.input offset:0 atIndex:0];
    [encoder setBuffer:engine.output offset:0 atIndex:1];
    NSUInteger width = MIN(count, engine.pipeline.threadExecutionWidth);
    [encoder dispatchThreads:MTLSizeMake(count, 1, 1) threadsPerThreadgroup:MTLSizeMake(width, 1, 1)];
    [encoder endEncoding];
    [command commit];
    [command waitUntilCompleted];
    if (command.status != MTLCommandBufferStatusCompleted)
        return command.error.localizedDescription ?: @"Metal command did not complete";
    return nil;
}

static NSDictionary *probe(int argc, const char **argv, FILE **reader, FILE **writer,
                           char **tempName, const char **outputPath) {
    if (argc < 2) fail(@"expected shader path");
    NSString *backend = @"auto";
    uint64_t parents = 65536, budgetMiB = 8;
    bool requestedCount = false;
    const char *inputPath = NULL;
    for (int i = 2; i < argc; i += 2) {
        if (i+1 >= argc) fail(@"expected --backend cpu|metal|auto, --parents N or --input PATH, --budget-mib N and optional --output PATH");
        if (!strcmp(argv[i], "--backend")) backend = @(argv[i+1]);
        else if (!strcmp(argv[i], "--parents")) { requestedCount = true; parents = number(argv[i+1]); }
        else if (!strcmp(argv[i], "--input")) inputPath = argv[i+1];
        else if (!strcmp(argv[i], "--output")) *outputPath = argv[i+1];
        else if (!strcmp(argv[i], "--budget-mib")) budgetMiB = number(argv[i+1]);
        else fail([NSString stringWithFormat:@"unknown argument %s", argv[i]]);
    }
    if (![@[@"cpu", @"metal", @"auto"] containsObject:backend]) fail(@"unsupported backend");
    if (!budgetMiB || budgetMiB > UINT64_MAX/(1<<20)) fail(@"invalid buffer budget");
    if (requestedCount && inputPath) fail(@"choose either --parents or --input");
    if (inputPath) {
        *reader = fopen(inputPath, "rb");
        if (!*reader) failIO("open input");
        struct stat st;
        if (fstat(fileno(*reader), &st) != 0) failIO("stat input");
        if (!S_ISREG(st.st_mode) || st.st_size % 64) fail(@"input must be a regular file containing complete 64-byte pairs");
        parents = st.st_size/64;
    }
    if (*outputPath) {
        if (asprintf(tempName, "%s.tmp.XXXXXX", *outputPath) < 0) failIO("temporary output name");
        int fd = mkstemp(*tempName);
        if (fd < 0) {
            free(*tempName);
            *tempName = NULL;
            failIO("create temporary output");
        }
        *writer = fdopen(fd, "wb");
        if (!*writer) { close(fd); failIO("open temporary output"); }
    }

    double start = now(), cpu = 0, gpu = 0;
    // One chunk holds 64 bytes of input, 32 bytes of CPU output and 32 bytes of GPU output per parent.
    size_t rows = MIN(parents, MIN(UINT64_C(262144), (budgetMiB << 20)/128));
    Engine *engine = nil;
    NSString *fallback = nil, *device = nil;
    BOOL automatic = [backend isEqualToString:@"auto"];
    const size_t pressureRows = 4096; // At most 384 KiB of CPU input and output under pressure.
    if (parents && automatic && criticalPressure()) {
        fallback = @"critical macOS memory pressure";
        rows = MIN(rows, pressureRows);
    } else if (parents && ![backend isEqualToString:@"cpu"]) {
        engine = [Engine new];
        size_t gpuRows = rows;
        fallback = prepare(engine, @(argv[1]), &gpuRows);
        device = engine.device.name;
        if (fallback) {
            if ([backend isEqualToString:@"metal"]) fail(fallback);
            engine = nil;
        } else rows = gpuRows;
    }
    NSMutableData *cpuInput = engine ? nil : [NSMutableData dataWithLength:64*rows];
    NSMutableData *reference = [[NSMutableData alloc] initWithLength:32*rows];
    size_t initialRows = rows;
    double setup = now() - start;
    uint64_t gpuParents = 0, chunks = 0;
    CC_SHA256_CTX summary;
    CC_SHA256_Init(&summary);
    for (uint64_t offset = 0; offset < parents;) @autoreleasepool {
        if (engine && automatic && !fallback && criticalPressure())
            fallback = @"critical macOS memory pressure";
        if (engine && fallback) {
            // Every prior dispatch completed and its pool drained. Release the GPU arrays
            // and shrink the CPU buffers before reading the next chunk from the stream.
            engine = nil;
            rows = MIN(rows, pressureRows);
            reference = [[NSMutableData alloc] initWithLength:32*rows];
            cpuInput = [[NSMutableData alloc] initWithLength:64*rows];
        }
        size_t n = MIN(rows, parents-offset);
        uint8_t *bytes = engine ? engine.input.contents : cpuInput.mutableBytes;
        if (*reader) {
            if (fread(bytes, 64, n, *reader) != n) fail(@"input ended early or could not be read");
        } else generate(bytes, n, offset);
        double t = now();
        cpuHashes(bytes, reference.mutableBytes, n);
        cpu += now()-t;
        const void *result = reference.bytes;
        if (engine && !fallback) {
            t = now();
            fallback = dispatchHashes(engine, n);
            gpu += now()-t;
            if (fallback && [backend isEqualToString:@"metal"]) fail(fallback);
            if (!fallback) {
                result = engine.output.contents;
                if (memcmp(result, reference.bytes, n*32))
                    fail([NSString stringWithFormat:@"Metal disagrees with CPU in chunk starting at parent %" PRIu64, offset]);
                gpuParents += n;
            }
        }
        CC_SHA256_Update(&summary, result, (CC_LONG)(n*32));
        if (*writer && fwrite(result, 32, n, *writer) != n) failIO("write digests");
        offset += n;
        ++chunks;
    }
    if (*reader && (fgetc(*reader) != EOF || ferror(*reader))) fail(@"input changed length or could not be read");
    if (*writer) {
        FILE *out = *writer;
        *writer = NULL;
        if (fclose(out) != 0) failIO("flush digests");
        if (link(*tempName, *outputPath) != 0) failIO("publish digests (output must be a new file)");
    }
    uint8_t checksum[32];
    CC_SHA256_Final(checksum, &summary);
    NSMutableString *hex = [NSMutableString new];
    for (int i = 0; i < 32; i++) [hex appendFormat:@"%02x", checksum[i]];
    NSString *actual = !parents ? @"none" : !gpuParents ? @"cpu" : gpuParents == parents ? @"metal" : @"mixed";
    return @{@"operation":@"sha256_parent_64", @"backend":actual, @"requested_backend":backend,
             @"fallback":fallback ?: NSNull.null, @"device":device ?: NSNull.null,
             @"parents":@(parents), @"metal_parents_checked":@(gpuParents), @"chunks":@(chunks),
             @"chunk_parents":@(initialRows), @"final_chunk_parents":@(rows),
             @"cpu_only_parents":@(parents-gpuParents), @"buffer_budget_mib":@(budgetMiB),
             @"setup_seconds":@(setup), @"cpu_reference_seconds":@(cpu),
             @"metal_dispatch_wait_seconds":@(gpu), @"total_seconds":@(now()-start),
             @"digests_sha256":hex};
}

int main(int argc, const char **argv) {
    @autoreleasepool {
        FILE *reader = NULL, *writer = NULL;
        char *tempName = NULL;
        const char *outputPath = NULL;
        @try {
            NSDictionary *report = probe(argc, argv, &reader, &writer, &tempName, &outputPath);
            NSError *error = nil;
            NSData *json = [NSJSONSerialization dataWithJSONObject:report options:NSJSONWritingSortedKeys error:&error];
            if (!json) fail(error.localizedDescription);
            if (fwrite(json.bytes, 1, json.length, stdout) != json.length || putchar('\n') == EOF) failIO("write report");
        } @catch (NSException *e) {
            fprintf(stderr, "%s\n", e.reason.UTF8String);
            return 1;
        } @finally {
            if (reader) fclose(reader);
            if (writer) fclose(writer);
            if (tempName) { unlink(tempName); free(tempName); }
        }
        return 0;
    }
}
