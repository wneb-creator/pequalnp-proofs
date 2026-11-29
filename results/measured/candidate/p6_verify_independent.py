from itertools import combinations
from pathlib import Path
import hashlib,json,time
start=time.monotonic()
# Independently generated row/column masks over all nine one-each inputs.
values=[]
for side in range(2):
 for k in range(3):values.append(sum((int((u,v)[side]==k)<< (3*u+v)) for u in range(3) for v in range(3)))
target=94

def all_formulas(leaves):
 # Bottom-up subset DP storing signatures only, not recursive expression trees.
 d={1<<i:{x} for i,x in enumerate(leaves)}
 for size in range(2,len(leaves)+1):
  for inds in combinations(range(len(leaves)),size):
   mask=sum(1<<i for i in inds); out=set()
   # No commutativity pruning: enumerate both ordered operand partitions.
   for left_size in range(1,size):
    for left_indices in combinations(inds,left_size):
     left=sum(1<<i for i in left_indices);right=mask^left
     for a in d[left]:
      for b in d[right]:out.add(a&b);out.add(a|b)
   d[mask]=out
 return d
base=all_formulas(values);checks=[]
assert target not in base[63]
for subset in range(1,64):
 outside=[values[i] for i in range(6) if not (subset>>i)&1]
 for shared in sorted(base[subset]):
  outer=all_formulas(outside+[shared,shared])
  full=(1<<(len(outside)+2))-1
  assert target not in outer[full],(subset,shared)
  checks.append([subset,shared,len(outer[full])])
prior=json.loads(Path(__file__).resolve().with_name('p6-one-share-result.json').read_text())
expected=sorted([x['subset'],x['shared_signature'],x['outer_signatures']] for x in prior['cases'])
assert sorted(checks)==expected
# Check original row/column deletion sequence and the all-indicators-essential invariant.
original=[[bool((815612>>(6*u+v))&1) for v in range(6)] for u in range(4)]
rows=[0,1,2,3];cols=[0,1,2,3,4,5];restriction=[]
def check_essential():
 a=[[original[u][v] for v in cols] for u in rows]
 row_witnesses=[];column_witnesses=[]
 for i in range(len(rows)):
  candidates=[(j,k) for j in range(len(rows)) for k in range(len(cols)) if a[i][k] and not a[j][k]]
  assert candidates
  row_witnesses.append([rows[i],rows[candidates[0][0]],cols[candidates[0][1]]])
 for k in range(len(cols)):
  candidates=[(i,l) for i in range(len(rows)) for l in range(len(cols)) if a[i][k] and not a[i][l]]
  assert candidates
  column_witnesses.append([cols[k],cols[candidates[0][1]],rows[candidates[0][0]]])
 restriction.append(dict(rows=list(rows),cols=list(cols),row_witnesses=row_witnesses,column_witnesses=column_witnesses))
check_essential()
for side,i in [('row',2),('col',1),('col',4),('col',5)]:
 (rows if side=='row' else cols).remove(i);check_essential()
assert rows==[0,1,3] and cols==[0,2,3]
assert sum(int(original[u][v])<<(3*i+j) for i,u in enumerate(rows) for j,v in enumerate(cols))==94
# Independently scalar-check supplied 11-gate upper witness, without trusting row logs.
w=json.loads(Path(__file__).resolve().with_name('54303-upper11.json').read_text());assert len(w['gates'])==11
for u in range(4):
 for v in range(6):
  wires=[i==u for i in range(4)]+[j==v for j in range(6)]
  for g in w['gates']:
   assert g['op'] in ('and','or') and len(g['inputs'])<=2
   assert all(type(k) is int and 0<=k<len(wires) for k in g['inputs'])
   args=[wires[k] for k in g['inputs']];wires.append(all(args) if g['op']=='and' else any(args))
  assert wires[w['output']]==original[u][v]
result={'verdict':'No <=6-gate circuit for the P6 promise; original54303 therefore needs >=11 by four restriction savings; explicit11 witness checked on all24 inputs. Mathematical/computational audit only, not Lean-checked.','case_count':len(checks),'all_case_counts_match_independent_enumerator':True,'restriction_invariants':restriction,'upper11_scalar_cases':24,'seconds':time.monotonic()-start}
Path(__file__).resolve().with_name('p6-independent-audit.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='restriction_invariants'},indent=2))
