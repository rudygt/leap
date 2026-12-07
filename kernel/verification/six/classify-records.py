"""Itemise each reached record by the module owning it, preserving mixed or unreviewed changes."""
import csv, gzip, json, subprocess, sys
from collections import Counter
from pathlib import Path
out=Path(sys.argv[1]); old,new=sys.argv[2:]
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
from closure import unpack
from importlib.machinery import SourceFileLoader
expr=SourceFileLoader('denote_delta',str(root/'denote-delta.py')).load_module().expr
def tables(pin):
 with gzip.open(out/(pin+'.jsonl.gz'),'rt') as f:
  roots={r for r,_ in json.loads(next(f))}
  owners={}; direct={}
  for line in f:
   record=json.loads(line);mod,name=record[0],record[1][0]; owners[name]=mod
   if name in roots: direct[name]=unpack(record,6)
 return owners,direct
a,x=tables(old);b,y=tables(new)
def basis(mod):
 if mod in ['Kernel.Funs','Kernel.Types']:return 'generated Rust body or type'
 if mod.startswith('Kernel.'):return 'linked kernel image: '+mod
 if mod.startswith('KernelModel.'):return 'linked library model'
 if mod.startswith(('LeapRefinement.','Layered.','SessionTheory.','ModuleTheory.','ImageTheory.')):return 'specification or proof declaration'
 return 'Lean, Aeneas, Metalean or library dependency'
rows=list(csv.DictReader((out/'per-root-records.tsv').open(),delimiter='\t'))
counts=Counter()
with (out/'per-root-record-origins.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['root','change','name','before_module','after_module','classification'])
 for r in rows:
  n=r['name']; mod=b.get(n) or a[n]; cls=basis(mod)
  counts[r['root'],r['change'],cls]+=1
  w.writerow([r['root'],r['change'],n,a.get(n,''),b.get(n,''),cls])
with (out/'origins-counts.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['root','change','classification','records'])
 for k,v in sorted(counts.items()):w.writerow([*k,v])
with (out/'root-type-nodes.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['root','path','before','after'])
 for name in sorted(x.keys() & y.keys()):
  oldr,newr=x[name],y[name]
  seen=set(); diffs=[]
  def cmp(i,j,path):
   if (i,j) in seen:return
   seen.add((i,j))
   aa,ac=expr(oldr[5],i); bb,bc=expr(newr[5],j)
   if aa!=bb:diffs.append([name,path,json.dumps(aa),json.dumps(bb)])
   if aa[0]==bb[0]:
    for k,(u,v) in enumerate(zip(ac,bc,strict=True)):cmp(u,v,path+'/'+str(k))
  cmp(oldr[4][0],newr[4][0],'type')
  w.writerows(diffs or [[name,'type','identical','identical']])
