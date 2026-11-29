"""Bounded monotone circuit synthesis; Lean independently checks the witness.

Requires z3-solver for the bounded search. No solver verdict is a mathematical
refutation. Only concrete circuits that pass scalar checking are returned.
"""
import time


def verify(n, m, mask, witness, budget):
    gates = witness["gates"]
    if len(gates) > budget:
        raise ValueError("witness exceeds the gate budget")
    for i, gate in enumerate(gates):
        if gate["op"] not in ("and", "or") or len(gate["inputs"]) > 2:
            raise ValueError("unsupported gate shape")
        if any(type(j) is not int or j < 0 or j >= n+m+i for j in gate["inputs"]):
            raise ValueError("gate does not read earlier wires")
    if type(witness["output"]) is not int or witness["output"] < 0:
        raise ValueError("invalid output")
    for u in range(n):
        for v in range(m):
            wires = [k == u for k in range(n)] + [k == v for k in range(m)]
            for gate in gates:
                args = [wires[j] for j in gate["inputs"]]
                wires.append(all(args) if gate["op"] == "and" else any(args))
            output = witness["output"]
            actual = wires[output] if output < len(wires) else False
            if actual != bool(mask & (1 << (u*m+v))):
                raise ValueError("witness fails scalar evaluation")


def synthesize(n, m, mask, budget, timeout_s):
    if any(type(x) is not int for x in (n, m, mask, budget)):
        raise ValueError("dimensions, mask and budget must be integers")
    if n <= 0 or m <= 0 or budget < 0 or mask < 0 or mask >= 1 << (n*m):
        raise ValueError("invalid finite circuit problem")
    if timeout_s <= 0:
        raise ValueError("timeout must be positive")
    started = time.monotonic()
    width, count = n*m, n+m
    inputs = [sum(1 << (u*m+v) for u in range(n) for v in range(m) if u == k) for k in range(n)]
    inputs += [sum(1 << (u*m+v) for u in range(n) for v in range(m) if v == k) for k in range(m)]
    def finish(gates, output, method):
        witness = {"n": n, "m": m, "mask": mask, "gates": gates, "output": output,
                   "method": method, "synthesis_seconds": time.monotonic()-started,
                   "scalar_cases_checked": n*m}
        verify(n,m,mask,witness,budget)
        return witness
    if mask == 0:
        return finish([],count,"constant-false")
    if mask in inputs:
        return finish([],inputs.index(mask),"input-wire")
    if mask == (1 << width)-1 and budget:
        return finish([{"op":"and","inputs":[]}],count,"constant-true")
    if budget == 0:
        raise RuntimeError("no zero-gate witness")
    # Two constructive covers, with shared subexpressions, before invoking SAT.
    for transpose in (False, True):
        circuit=[]
        common={}
        def gate(op,a,b):
            if a==b: return a
            key=(op,*sorted((a,b)))
            if key not in common:
                common[key]=count+len(circuit)
                circuit.append({"op":op,"inputs":list(key[1:])})
            return common[key]
        def union(wires):
            out=wires[0]
            for wire in wires[1:]: out=gate("or",out,wire)
            return out
        terms=[]
        for u in range(m if transpose else n):
            selected=[v for v in range(n if transpose else m)
                      if mask & (1 << (v*m+u if transpose else u*m+v))]
            if selected:
                own=n+u if transpose else u
                other=union([v if transpose else n+v for v in selected])
                terms.append(gate("and",own,other))
        output=union(terms)
        if len(circuit)<=budget:
            return finish(circuit,output,"column-cover" if transpose else "row-cover")
    try:
        import z3
    except ImportError as exc:
        raise RuntimeError("bounded synthesis requires the z3-solver Python package") from exc
    bits=(count+budget).bit_length()
    solver=z3.SolverFor("QF_BV")
    solver.set(timeout=max(1,int(timeout_s*1000)))
    values=[z3.BitVecVal(x,width) for x in inputs]
    specs=[]
    pads=[]
    def mux(index,choices):
        out=choices[-1]
        for j in reversed(range(len(choices)-1)):
            out=z3.If(index==j,choices[j],out)
        return out
    for i in range(budget):
        a,b=z3.BitVecs(f"a_{i} b_{i}",bits)
        op=z3.Bool(f"and_{i}")
        value=z3.BitVec(f"value_{i}",width)
        pad=z3.Bool(f"padding_{i}")
        solver.add(z3.ULT(b,count+i))
        if i==0:
            solver.add(z3.Not(pad))
        else:
            solver.add(z3.Implies(pad,z3.And(a==count+i-1,b==a)))
            solver.add(z3.Implies(pads[-1],pad))
        solver.add(z3.Implies(z3.Not(pad),z3.ULT(a,b)))
        solver.add(value==z3.If(op,mux(a,values)&mux(b,values),mux(a,values)|mux(b,values)))
        solver.add(z3.Implies(z3.Not(pad),z3.And(*[value!=v for v in values])))
        values.append(value);specs.append((a,b,op));pads.append(pad)
    solver.add(values[-1]==mask)
    # If an input indicator is unread, its neighborhood is contained in every
    # other neighborhood on that side: all remaining indicators are false on
    # its row/column, and the circuit is monotone in those remaining indicators.
    rows=[(mask >> (u*m)) & ((1 << m)-1) for u in range(n)]
    cols=[sum(((mask >> (u*m+v)) & 1) << u for u in range(n)) for v in range(m)]
    required=[u for u in range(n) if any(rows[u] & ~rows[v] for v in range(n) if v!=u)]
    required += [n+u for u in range(m) if any(cols[u] & ~cols[v] for v in range(m) if v!=u)]
    for j in required:
        solver.add(z3.Or(*[z3.Or(a==j,b==j) for a,b,_ in specs]))
    for i in range(budget-1):
        solver.add(z3.Or(*[z3.Or(a==count+i,b==count+i) for a,b,_ in specs[i+1:]]))
        a,b,_=specs[i]; c,d,_=specs[i+1]
        # Kahn ordering by the largest predecessor gives nondecreasing b;
        # newly ready gates have a larger predecessor than already-ready gates.
        solver.add(z3.ULE(b,d),z3.Implies(b==d,z3.ULE(a,c)))
    # All required inputs and intermediate gates consume a fan-in slot. The
    # remaining slots bound every wire's fanout; this is only redundant pruning.
    max_fanout=budget+2-len(required)
    if max_fanout < 1:
        raise RuntimeError("too many required input wires for the gate budget")
    for j in range(count+budget-1):
        uses=[child==j for i,(a,b,_) in enumerate(specs) if j<count+i for child in (a,b)]
        if len(uses)>max_fanout:
            solver.add(z3.AtMost(*uses,max_fanout))
    remaining=timeout_s-(time.monotonic()-started)
    if remaining<=0:
        raise RuntimeError("synthesis time budget exhausted while constructing constraints")
    solver.set(timeout=max(1,int(remaining*1000)))
    status=solver.check()
    if status!=z3.sat:
        reason=solver.reason_unknown() if status==z3.unknown else "no witness in this encoding"
        raise RuntimeError(f"bounded synthesis returned {status}: {reason}")
    model=solver.model()
    circuit=[]
    for i,(a,b,op) in enumerate(specs):
        if z3.is_true(model.eval(pads[i])): break
        circuit.append({"op":"and" if z3.is_true(model.eval(op)) else "or",
                        "inputs":[model.eval(a).as_long(),model.eval(b).as_long()]})
    result=finish(circuit,count+len(circuit)-1,"z3-finite-vector")
    result["solver"]=z3.get_version_string()
    return result
