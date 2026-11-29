import functools,itertools,json,time,pathlib
started=time.monotonic()
n,m=3,3
inputs=[sum(1<<(u*m+v) for u in range(n) for v in range(m) if u==i) for i in range(n)]+[sum(1<<(u*m+v) for u in range(n) for v in range(m) if v==i) for i in range(m)]
target=sum(1<<(u*m+v) for u,v in [(0,1),(0,2),(1,0),(1,1),(2,0)])
def table(vals):
 @functools.lru_cache(None)
 def dp(mask):
  if mask&(mask-1)==0:
   i=mask.bit_length()-1;return {vals[i]:i}
  out={};a=(mask-1)&mask
  while a:
   b=mask^a
   if a<b:
    for x,ex in dp(a).items():
     for y,ey in dp(b).items():
      out.setdefault(x&y,('and',ex,ey));out.setdefault(x|y,('or',ex,ey))
   a=(a-1)&mask
  return out
 return dp
base=table(inputs)
cases=[]
assert target not in base(63)
found=None
for subset in range(1,64):
 other=[i for i in range(6) if not subset>>i&1]
 for signature,ex in base(subset).items():
  vals=[inputs[i] for i in other]+[signature,signature]
  outer=table(vals)((1<<len(vals))-1)
  hit=outer.get(target)
  cases.append({'subset':subset,'shared_signature':signature,'outer_signatures':len(outer),'found':hit is not None})
  if hit is not None:
   found={'subset':subset,'shared_formula':ex,'other_inputs':other,'outer_formula':hit};break
 if found:break
 print(subset,len(base(subset)),len(cases),flush=True)
result={'n':n,'m':m,'target':target,'input_signatures':inputs,'found':found,'cases':cases,'seconds':time.monotonic()-started,'scope':'All binary AND/OR circuits using all six input wires and at most six gates, after pruning and constant/unary elimination. At most one wire has fanout two; its cone and remaining duplicated-leaf formula are enumerated exactly.'}
pathlib.Path(__file__).resolve().with_name('p6-one-share-result.json').write_text(json.dumps(result,indent=2)+'\n')
print('FOUND',found,'SECONDS',result['seconds'],flush=True)
