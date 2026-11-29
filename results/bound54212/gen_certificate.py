#!/usr/bin/env python3
"""Emit adaptive kernel-checkable live-search claims, no external verdict trusted."""
import functools,json,sys
GOAL=288361;FULL=(1<<24)-1;BAD=FULL^GOAL
INPUTS=(63,4032,258048,16515072,266305,532610,1065220,2130440,4260880,8521760)
POS=tuple(i for i in range(24) if GOAL>>i&1)
def valid(ws):
    for p in POS:
        t=FULL
        for w in ws:
            if w>>p&1:t&=w
        if t&BAD:return False
    return True
@functools.lru_cache(None)
def children(k,ws):
    out=[];trans=0
    for i,a in enumerate(ws):
        for j in range(i+1,len(ws)):
            b=ws[j];r=ws[:i]+ws[i+1:j]+ws[j+1:]
            for kept in (r,(a,)+r,(b,)+r,(a,b)+r):
                if len(kept)+1>k:continue
                for z in(a&b,a|b):
                    if z in ws:continue
                    trans+=1
                    t=(z,)+kept
                    if valid(t):out.append(t)
    return tuple(out),trans
@functools.lru_cache(None)
def cost(k,ws):
    ch,tr=children(k,ws)
    return tr+sum(cost(k-1,tuple(sorted(t))) for t in ch)

def make(cap):
    nodes={};seq=[];leafcost=[]
    def visit(k,ws):
        key=(k,ws)
        if key in nodes:return nodes[key]
        c=cost(k,tuple(sorted(ws)))
        ch=None
        if c>cap:
            ch=[visit(k-1,tuple(sorted(t))) for t in children(k,ws)[0]]
        else:leafcost.append(c)
        idx=len(seq);nodes[key]=idx;seq.append((k,ws,ch))
        return idx
    root=visit(10,INPUTS)
    signatures=sorted({w for _,ws,_ in seq for w in ws})
    names={w:'w'+str(i) for i,w in enumerate(signatures)}
    def expanded(w):
        out=0
        neg=tuple(i for i in range(24) if not (GOAL>>i&1))
        for i,a in enumerate(POS):
            for j,b in enumerate(neg):
                bit=i*15+j
                if w>>a&1:out|=1<<bit
                if w>>b&1:out|=1<<(135+bit)
        return out
    out=['namespace Bound54212Check','']
    for w in signatures:
        n=expanded(w)
        out+=['def '+names[w]+' : W := pack '+' '.join(str((n>>(64*j))&((1<<64)-1)) for j in range(5))]
    out+=['']
    for i,(k,ws,ch) in enumerate(seq):
        n='s'+str(i);h=n+'_bad'
        out+=['def '+n+' : List W := ['+', '.join(names[w] for w in ws)+']','']
        out+=['set_option maxRecDepth 16000 in','set_option maxHeartbeats 8000000 in']
        out+=['lemma '+h+' : ¬ Bound54212Live.live basicOps goal '+str(k)+' '+n+'.toFinset := by']
        if ch is None:
            out+=['  exact not_live_of_search '+str(k)+' '+n+' (by decide) (by decide +kernel)','']
        else:
            ch=list(dict.fromkeys(ch))
            cs='['+', '.join('s'+str(j) for j in ch)+']'
            out+=['  apply not_live_of_successors '+str(k-1)+' '+n+' '+cs+' (by decide) (by decide)',
                  '  · decide +kernel',
                  '  · simp only [List.forall_mem_cons]']
            if ch:out+=['    exact ⟨'+', '.join('s'+str(j)+'_bad' for j in ch)+', by simp⟩','']
            else:out+=['    simp','']
    out+=['lemma initial_not_live : ¬ Bound54212Live.live basicOps goal 10 inputs.toFinset := s'+str(root)+'_bad','','end Bound54212Check','']
    info={'cap':cap,'nodes':len(seq),'leaves':len(leafcost),'leaf_transitions':sum(leafcost),'maximum_leaf':max(leafcost),'bytes':len('\n'.join(out).encode()),'distinct_signatures':len(signatures)}
    return '\n'.join(out),info,seq
if __name__=='__main__':
    cap=int(sys.argv[1]) if len(sys.argv)>1 else 6000
    text,info,seq=make(cap)
    print(json.dumps(info),file=sys.stderr)
    print(text,end='')
