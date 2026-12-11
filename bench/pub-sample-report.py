#!/usr/bin/env python3
"""Publish-arena allocation sites from a `LEAP_PUB_SAMPLE` build log.

Usage: pub-sample-report.py BUILD_LOG BIN [TOP]

Symbolizes the `[pub-sample]` return addresses against BIN (using the `[pub-sample-anchor]` line for the load bias) and
prints the sampled bytes by owner, by function (inclusive, the binary's own functions) and by call site (the innermost
frames outside allocation and collection code).
"""
import collections
import re
import subprocess
import sys

OWNERS = {0: 'none', 1: 'freeze_base', 2: 'restore:enter', 3: 'restore:entries', 4: 'restore:consts', 5: 'restore:kernel',
          6: 'restore:records', 7: 'restore:warm', 8: 'compile_module', 9: 'info_prepare', 10: 'absorb_learned',
          11: 'fork_seal', 12: 'info_load'}
SKIP = re.compile(r'^(leap_allocator_|pub_sample|malloc|calloc|realloc|posix_memalign|aligned_alloc|_Unwind|__rust_|__rdl_|'
                  r'alloc::|core::|std::|hashbrown::|<alloc::|<core::|<std::|<hashbrown::|im::|<im::|smallvec::|<smallvec::|'
                  r'leap_elab::shared::|<leap_elab::shared::|lean_rt::obj::alloc|leap_sys::)')


def main():
    log, binary = sys.argv[1], sys.argv[2]
    top = int(sys.argv[3]) if len(sys.argv) > 3 else 60
    anchor = None
    samples = []
    with open(log, errors='replace') as f:
        for line in f:
            if line.startswith('[pub-sample-anchor]'):
                anchor = int(line.split()[1], 16)
            elif line.startswith('[pub-sample]'):
                head, _, frames = line.partition('|')
                _, owner, size = head.split()
                samples.append((int(owner, 16), int(size, 16), [int(a, 16) for a in frames.split()]))
    if anchor is None:
        sys.exit('no [pub-sample-anchor] line')
    nm = subprocess.run(['nm', binary], capture_output=True, text=True, check=True).stdout
    static = next(int(l.split()[0], 16) for l in nm.splitlines() if l.endswith(' leap_allocator_pub_alloc'))
    bias = anchor - static
    addrs = sorted({a for _, _, fr in samples for a in fr})
    rel = [a - bias - 1 for a in addrs]
    out = subprocess.run(['addr2line', '-e', binary, '-f', '-C', '-i', '-a'], input='\n'.join(f'{r:x}' for r in rel),
                         capture_output=True, text=True, check=True).stdout.splitlines()
    names = {}
    cur = None
    i = 0
    while i < len(out):
        if out[i].startswith('0x'):
            cur = int(out[i], 16) + bias + 1
            names[cur] = []
            i += 1
            continue
        fn = re.sub(r'::h[0-9a-f]{16}$', '', out[i])
        loc = out[i + 1] if i + 1 < len(out) else '??'
        loc = re.sub(r'^.*/(elab|lean-rt|leap-sys)/', r'\1/', loc)
        names[cur].append((fn, loc))
        i += 2
    total = sum(s for _, s, _ in samples)
    mib = lambda b: b / (1 << 20)
    print(f'{len(samples)} samples, {mib(total):.1f} MiB sampled')
    by_owner = collections.Counter()
    by_fn = collections.Counter()
    by_site = collections.Counter()
    by_owner_site = collections.defaultdict(collections.Counter)
    for owner, size, frames in samples:
        o = OWNERS.get(owner & 0xff, str(owner & 0xff))
        by_owner[o] += size
        flat = [n for a in frames for n in names.get(a, [('??', '??')])]
        own = [(fn, loc) for fn, loc in flat if 'leap_elab' in fn or 'lean_rt' in fn or loc.startswith(('elab/', 'lean-rt/'))]
        for fn in {fn for fn, _ in own}:
            by_fn[fn] += size
        site = [f'{fn} ({loc})' for fn, loc in own if not SKIP.match(fn)][:6]
        key = ' <- '.join(site) or '(no own frame)'
        by_site[key] += size
        by_owner_site[o][key] += size
    print('\n=== BY OWNER (MiB) ===')
    for k, v in by_owner.most_common():
        print(f'{mib(v):9.1f}  {k}')
    print(f'\n=== TOP {top} FUNCTIONS, INCLUSIVE (MiB) ===')
    for k, v in by_fn.most_common(top):
        print(f'{mib(v):9.1f}  {k}')
    print(f'\n=== TOP {top} SITES (MiB) ===')
    for k, v in by_site.most_common(top):
        print(f'{mib(v):9.1f}  {k}')
    for o, c in sorted(by_owner_site.items(), key=lambda kv: -by_owner[kv[0]]):
        print(f'\n=== {o}: TOP 15 SITES (MiB) ===')
        for k, v in c.most_common(15):
            print(f'{mib(v):9.1f}  {k}')


if __name__ == '__main__':
    main()
