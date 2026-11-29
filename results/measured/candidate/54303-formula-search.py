import itertools,json,time
from pathlib import Path
p=Path(__file__).resolve().with_name('54303-obstruction.json')
d=json.loads(p.read_text());n,m=4,6;mask=d['mask'];start=time.monotonic()
vals=[sum(1<<(m*u+v) for u in range(n) for v in range(m) if u==i) for i in range(n)]
vals += [sum(1<<(m*u+v) for u in range(n) for v in range(m) if v==j) for j in range(m)]
cases=[c for c in d['certificates'] if c['remaining_induced_P4'] is None]
cases.sort(key=lambda c:-(len(c['deleted_rows'])+len(c['deleted_cols'])))
for c in cases:
 S=c['deleted_rows']+[n+v for v in c['deleted_cols']];h=0
 for i in S:h|=vals[i]
 outside=[i for i in range(10) if i not in S];v=[vals[i] for i in outside]+[h,h];N=len(v);FULL=(1<<N)-1
 print('CASE',S,'leaves',N,flush=True)
 dp={1<<i:{v[i]:i} for i in range(N)}
 for size in range(2,N+1):
  for inds in itertools.combinations(range(N),size):
   sub=sum(1<<i for i in inds);a=(sub-1)&sub;anchor=sub&-sub;out={}
   while a:
    b=sub^a
    if b and a&anchor:
     for x in dp[a]:
      for y in dp[b]:
       out.setdefault(x&y,('&',a,x,b,y));out.setdefault(x|y,('|',a,x,b,y))
    a=(a-1)&sub
   dp[sub]=out
  total=sum(len(dp[sum(1<<i for i in inds)]) for inds in itertools.combinations(range(N),size))
  print('size',size,'total-values',total,'elapsed',time.monotonic()-start,flush=True)
  if time.monotonic()-start>300:raise SystemExit('deadline')
 def recover(sub,x):
  ent=dp[sub][x]
  if isinstance(ent,int):return outside[ent] if ent<len(outside) else 'H'
  op,a,x,b,y=ent;return [op,recover(a,x),recover(b,y)]
 if mask in dp[FULL]:
  ans={'S':S,'formula':recover(FULL,mask),'target':mask}
  print('SAT',json.dumps(ans),flush=True)
  Path(__file__).resolve().with_name('54303-formula-answer.json').write_text(json.dumps(ans,indent=2)+'\n');break
 print('UNSAT CASE',S,flush=True)
else:print('ALL CASES UNSAT',flush=True)
