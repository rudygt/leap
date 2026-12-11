"""Itemise owner fields and payloads independently in the complete six-root export."""
import csv, gzip, hashlib, json, subprocess, sys
from pathlib import Path
out=Path(sys.argv[1]); old,new=sys.argv[2:]
def load(pin):
    with gzip.open(out/(pin+'.jsonl.gz'),'rt') as f:
        header=json.loads(next(f)); records={}; image=None
        for line in f:
            owner,record=json.loads(line); name=record[0]
            assert name not in records
            records[name]=(owner,hashlib.sha256(json.dumps(record,separators=(',',':'),ensure_ascii=False).encode()).hexdigest())
            if name=='Leap.EndStatement.extractedImage':
                nodes=record[1][1][1][1]; image=[json.loads(val.removeprefix('Lean.Literal.strVal ')) for tag,val in nodes if tag=='literal']
                assert ['const',['Bool.false',[]]] in nodes
        return header,records,image
h,a,ai=load(old);k,b,bi=load(new)
assert h==k
with (out/'owner-and-payload.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n'); w.writerow(['declaration','change','owner_before','owner_after','payload_before','payload_after'])
    for n in sorted(a.keys()|b.keys()):
        x=a.get(n,('','')); y=b.get(n,('',''))
        if x!=y:
            change=('added' if n not in a else 'removed' if n not in b else 'owner only' if x[1]==y[1] else 'payload' if x[0]==y[0] else 'owner and payload')
            w.writerow([n,change,x[0],y[0],x[1],y[1]])
keys=['commit','sources','generated','charon','aeneas','lean']
assert len(ai)==len(bi)==len(keys)
stamp=dict(l.split(' ',1) for l in subprocess.check_output(['git','show',new+':kernel/verification/refinement/generated/Kernel/Generated.stamp'],text=True).splitlines())
with (out/'elaborated-identity.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['field','compiled_before','compiled_after','stamp_after'])
    for key,x,y in zip(keys,ai,bi,strict=True):
        w.writerow([key,x,y,stamp[key]])
        assert y==stamp[key],(key,y,stamp[key])
print(len(a),'→',len(b),'records; checked compiled image fields against the stamp')
