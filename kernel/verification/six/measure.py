#!/usr/bin/env python3
from pathlib import Path
import csv,gzip,hashlib,json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
d=Path(sys.argv[1])
from closure import dependencies,trace
def load(pin):
    with gzip.open(d/(pin+'.jsonl.gz'),'rt') as f:
        header=json.loads(next(f))
        records={}
        edges={}
        for line in f:
            record=json.loads(line)
            name=record[1][0]
            assert name not in records
            records[name]=hashlib.sha256(line.rstrip('\n').encode()).hexdigest()
            edges[name]=dependencies(record)
    roots=[r for r,_ in header]
    axioms={r:set() for r in roots}
    for r,n in csv.reader((d/(pin+'-axioms.tsv')).read_text().splitlines(),delimiter='\t'):
        axioms[r].add(n)
    return header,records,{r:set(trace([r],edges)) for r in roots},axioms
before, after = sys.argv[2:]
h0,a,ea,xa=load(before)
h1,b,eb,xb=load(after)
assert set(map(tuple,h0)) <= set(map(tuple,h1))
def table(path,head,rows):
    with (d/path).open('w') as f:
        writer=csv.writer(f,delimiter='\t',lineterminator='\n');writer.writerow(head);writer.writerows(rows)
summaries=[];records=[];axioms=[];contracts=[]
for root,_ in h0:
    pa,pb=ea[root],eb[root]
    added=pb-pa;removed=pa-pb;changed={n for n in pa&pb if a[n]!=b[n]}
    summaries.append([root,a[root],b[root],len(pa),len(pb),len(added),len(removed),len(changed),len(xa[root]),len(xb[root])])
    for change,names in [('added',added),('removed',removed),('changed',changed)]:
        records.extend((root,change,n,a.get(n,''),b.get(n,'')) for n in sorted(names))
    for change,names in [('added',xb[root]-xa[root]),('removed',xa[root]-xb[root])]:
        axioms.extend((root,change,n) for n in sorted(names))
    for n in ['QuoteCallSpec','QuoteBodySpec','QuoteLoopSpec','QuoteContract']:
        n='Layered.Check.'+n
        contracts.append((root,n,n in pa,n in pb))
table('roots.tsv',['root','record_before','record_after','before_count','after_count','added','removed','changed','axioms_before','axioms_after'],summaries)
table('per-root-records.tsv',['root','change','name','before','after'],records)
table('per-root-axioms.tsv',['root','change','name'],axioms)
table('removed-contracts.tsv',['root','name','before','after'],contracts)
