#!/usr/bin/env python3
"""Independent finite obstruction search for the 4-by-6 promise relation.

This does not claim to enumerate arbitrary circuits.  It checks every possible
shared-variable set in the structural one-shared-wire reduction, and verifies
an explicit 11-gate upper witness using the root circuit evaluator semantics.
Only the Python standard library is needed.
"""
import itertools
import json
import time
import resource

N, M, MASK = 4, 6, 288361
A = tuple(tuple(bool(MASK & (1 << (M*u+v))) for v in range(M)) for u in range(N))
V = tuple(range(N+M))

def edge(i,j):
    if i >= N:
        i,j = j,i
    return i < N <= j and A[i][j-N]

def neighbors(i):
    return tuple(j for j in V if edge(i,j))

NEIGHBORS = tuple(neighbors(i) for i in V)

def three_one_block(deleted):
    for a,b in itertools.combinations((i for i in range(N) if i not in deleted),2):
        for c,d in itertools.combinations((j for j in range(N,N+M) if j not in deleted),2):
            values = (edge(a,c),edge(a,d),edge(b,c),edge(b,d))
            if sum(values)==3:
                return {"left":[a,b], "right":[c-N,d-N], "entries":list(values)}
    return None

def independent(s):
    return not any(edge(a,b) for a,b in itertools.combinations(s,2))

def same_side_twins(s):
    return all(NEIGHBORS[a]==NEIGHBORS[b]
               for a,b in itertools.combinations(s,2) if (a<N)==(b<N))

def root_eval(gates, output, u,v):
    wires = [i==u for i in range(N)] + [j==v for j in range(M)]
    for op,ins in gates:
        read = [wires[i] if i < len(wires) else False for i in ins]
        wires.append(all(read) if op=="and" else any(read))
    return wires[output] if output<len(wires) else False

# Written independently from the row neighborhoods. Share p OR s between a,b.
UPPER = [
    ("or",(4,7)), ("or",(10,9)), ("and",(0,11)),
    ("or",(10,8)), ("and",(1,13)), ("or",(5,6)),
    ("and",(2,15)), ("and",(3,4)), ("or",(12,14)),
    ("or",(16,17)), ("or",(18,19)),
]

def main():
    start=time.perf_counter()
    assert all(0<len(ns)<(M if i<N else N) for i,ns in enumerate(NEIGHBORS))
    candidates=[]
    counts={"all_nonempty_subsets":0,"independent":0,"same_side_twins":0,
            "independent_and_twins":0,"surviving_p4":0,"counterexamples":0}
    for bits in range(1,1<<(N+M)):
        s=tuple(i for i in V if bits>>i&1)
        counts["all_nonempty_subsets"]+=1
        ind=independent(s)
        tw=same_side_twins(s)
        counts["independent"]+=ind
        counts["same_side_twins"]+=tw
        if not (ind and tw):
            continue
        counts["independent_and_twins"]+=1
        block=three_one_block(s)
        counts["surviving_p4"]+=block is not None
        counts["counterexamples"]+=block is None
        candidates.append({"shared_vertices":list(s),"p4":block})
    assert counts["all_nonempty_subsets"]==1023
    assert counts["independent_and_twins"]==29
    assert counts["counterexamples"]==0
    assert three_one_block(()) is not None
    assert len(UPPER)==11
    scalar_cases=[]
    for u,v in itertools.product(range(N),range(M)):
        actual=root_eval(UPPER,20,u,v)
        assert actual==A[u][v]
        scalar_cases.append({"u":u,"v":v,"expected":A[u][v],"actual":actual})
    result={"matrix":[list(r) for r in A],"neighborhoods":[list(x) for x in NEIGHBORS],
            "counts":counts,"eligible_sets":candidates,
            "upper_bound":{"gates":[{"op":op,"inputs":list(ins)} for op,ins in UPPER],
                           "output":20,"size":11,"scalar_cases":scalar_cases},
            "scope":"Finite obstruction plus explicit upper witness; general DAG reduction is not machine checked here.",
            "elapsed_seconds":time.perf_counter()-start,
            "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    print(json.dumps(result,indent=2,sort_keys=True))

if __name__=="__main__":
    main()
