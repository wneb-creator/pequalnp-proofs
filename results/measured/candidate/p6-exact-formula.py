"""Complete finite search after the proved unique-shared-wire reduction; no SAT solver."""
import itertools,json,time
from pathlib import Path
start=time.monotonic();n=m=3;target=94
A=[[bool(target>>(m*u+v)&1) for v in range(m)] for u in range(n)]
rows=[{v for v in range(m) if A[u][v]} for u in range(n)]
cols=[{u for u in range(n) if A[u][v]} for v in range(m)]
assert all(0<len(r)<m for r in rows) and all(0<len(c)<n for c in cols)
vals=[sum(1<<(m*u+v) for u in range(n) for v in range(m) if u==i) for i in range(n)]
vals += [sum(1<<(m*u+v) for u in range(n) for v in range(m) if v==j) for j in range(m)]
cert=[];p4cases=[]
for bits in range(1,1<<(n+m)):
 ls=[u for u in range(n) if bits>>u&1];rs=[v for v in range(m) if bits>>(n+v)&1]
 if any(A[u][v] for u in ls for v in rs) or any(rows[u]!=rows[w] for u in ls for w in ls) or any(cols[v]!=cols[w] for v in rs for w in rs):continue
 remu=[u for u in range(n) if u not in ls];remv=[v for v in range(m) if v not in rs]
 w=next(({'rows':list(us),'cols':list(vs)} for us in itertools.combinations(remu,2) for vs in itertools.combinations(remv,2) if sum(A[u][v] for u in us for v in vs)==3),None)
 if w:p4cases.append({'S':ls+[n+v for v in rs],'P4':w});continue
 S=ls+[n+v for v in rs];h=0
 for i in S:h|=vals[i]
 outside=[i for i in range(n+m) if i not in S];v=[vals[i] for i in outside]+[h,h];N=len(v);FULL=(1<<N)-1
 dp={1<<i:{v[i]} for i in range(N)};layers=[]
 for size in range(2,N+1):
  for inds in itertools.combinations(range(N),size):
   sub=sum(1<<i for i in inds);a=(sub-1)&sub;anchor=sub&-sub;out=set()
   while a:
    b=sub^a
    if b and a&anchor:
     for x in dp[a]:
      for y in dp[b]:out.add(x&y);out.add(x|y)
    a=(a-1)&sub
   dp[sub]=out
  layers.append({'size':size,'distinct_values_across_subsets':sum(len(dp[sum(1<<i for i in inds)]) for inds in itertools.combinations(range(N),size))})
 assert target not in dp[FULL],S
 cert.append({'S':S,'leaves':N,'layers':layers,'full_masks':sorted(dp[FULL]),'target_absent':True})
print(json.dumps({'target':target,'matrix':A,'primary_masks':vals,'all_63_nonempty_subsets_checked':True,'eligible_S':len(cert)+len(p4cases),'P4_rejections':p4cases,'formula_rejections':cert,'all_complete':True,'elapsed_seconds':time.monotonic()-start,'qualification':'Finite exact enumeration plus written structural argument, not Lean-checked.'},indent=2))
