# L-meta-54303 has minimum 11, not the posted 10

This is a written mathematical reduction with a complete reproducible finite computation. It is not a Lean-checked refutation. No solver timeout or unsuccessful synthesis is used to infer a lower bound.

The posted 4 by 6 relation has mask 815612 and rows

- a: r,s,t,u;
- b: p,q,r;
- c: p,q,r;
- d: p,q.

Every vertex is nonisolated, and no row or column is full. The 11-gate witness in `54303-upper11.json` was evaluated independently, using scalar booleans, on all 24 promised inputs; all outputs agree with the mask.

## Reduction to a six-vertex path

In any monotone AND/OR circuit representing a bipartite graph with no isolated vertex and no full row or column, every primary indicator is essential. Indeed, omitting a left indicator makes any positive entry in its row force its entire column positive, by monotonicity. The symmetric argument applies on the right.

Set c, q, t, and u to false, in that order. After every deletion the remaining graph still has no isolated vertex and no full row or column: it consists of the six-vertex path below, with some duplicated vertices still present. Thus the next variable being deleted is essential to the current restricted graph. Any circuit computing it must read that variable in a gate feeding the output. Setting it false simplifies at least one gate: AND(false,x)=false and OR(false,x)=x. Remove that gate and propagate constants, without increasing any remaining gate count. Missing/future wires, constants and unary gates may first be simplified as in the general argument in the prior obstruction.

Consequently, any circuit of at most 10 gates for the original relation would yield a circuit of at most 6 gates on the remaining six variables a,b,d,p,r,s. Its matrix is

    0 1 1
    1 1 0
    1 0 0

with row-major mask 94. This graph is the path s-a-r-b-p-d.

## Why a six-gate circuit for this path has one shared wire

Normalize a hypothetical circuit, removing unused gates, unary/copy gates, duplicate gate inputs, constants, and unread or future wires (which evaluate false). All six primary variables are essential. For g remaining binary gates, its connected DAG has 6+g vertices and 2g edges. Every vertex except the output has at least one outgoing edge, so g>=5. At g=5 it is read-once; at g=6 exactly one wire has fanout two and every other non-output wire has fanout one.

A read-once AND/OR formula representing a graph without full rows or columns gives a disjoint union of complete bipartite components. To see this, positive singleton assignments are impossible. Split the formula at its top OR gates. Each summand is rooted at an AND with disjoint leaf sets, and on a two-hot assignment its two children must each receive one active leaf. Its edges are the two disjoint rectangles between the singleton-positive left leaves of one child and right leaves of the other, in both directions. Distinct summands have disjoint leaves. Such a graph has no 2 by 2 submatrix with exactly three ones; the path does. Thus g=5 is impossible.

For g=6 let H be the unique fanout-two wire, S the set of primary leaves feeding it, and F(z,x) the outer formula with two occurrences of z=H and one occurrence of each outside variable. The ancestors of H form a read-once subformula; no variable of S occurs outside it.

F(1,0) must be false. Otherwise the Boolean identity F(z,x)=z OR F(0,x) holds by monotonicity. Simplifying F(0,x) gives a read-once formula on the outside variables or false. Replacing F by H OR F(0,x) would therefore give a read-once representation, contradicting the preceding paragraph.

F(0,e_j) must be false for every outside singleton j; otherwise its full row or column would be positive. If any i in S fails to make H true alone, then a promised pair containing i has output false both when its partner is outside S (F(0,e_j)=false) and when inside S (F(0,0)=F(1,0)=false). That would isolate i. Hence every i in S makes H true alone. In a read-once AND/OR formula this forces every gate of H to be OR: a leaf under an AND leaves the disjoint other child false. Therefore H=OR(S).

It follows that S is independent; its vertices on each side must be twins; and deleting S must leave a disjoint union of bicliques (set z=0 and apply the read-once argument).

## Complete finite remainder

The path has no same-side twins. Checking all 63 nonempty subsets gives ten independent same-side-twin eligible S; five retain a three-one 2 by 2 block and are excluded. Number the inputs a,b,d,p,r,s as 0,1,2,3,4,5. The remaining five possibilities are listed below. The two appearances of H are treated as distinct leaves of the outer tree, with the same truth mask.

| S | Outer leaves | Distinct complete formula truth masks | Mask 94 present? |
|---|---:|---:|---|
| {1} | 7 | 392 | No |
| {0,3} | 6 | 199 | No |
| {4} | 7 | 392 | No |
| {2,4} | 6 | 199 | No |
| {1,5} | 6 | 199 | No |

These are exhaustive computations, using `p6-exact-formula.py`, not solver outcomes. For each nonempty subset A of the labelled leaves, let V(A) be the set of 9-bit truth masks of all read-once binary AND/OR trees with exactly those leaves. For a singleton leaf, V is its one mask. For larger A the script computes exactly

    V(A) = union over unordered nonempty partitions A=B+C
             {x AND y, x OR y : x in V(B), y in V(C)}.

Induction on the tree proves this recurrence complete and sound: its root partitions the leaves, and conversely each choice constructs a tree. Bitwise operations evaluate all nine promised inputs simultaneously. No pruning, approximations, SAT solver, timeout, or assumed formula shape is involved. `p6-exact-formula.json` records every final mask, intermediate counts, primary masks, and excluded-set witnesses. All five full sets omit 94. The computation completed in about 0.03 seconds.

Hence the path requires at least seven gates. The four variable deletions prove the original relation requires at least eleven. Together with the scalar-checked explicit eleven-gate circuit, its mathematical minimum is eleven and the posted at-most-ten statement is false.

As a second, larger check, `54303-formula-search.py` applies the unique-shared-wire reduction directly to all ten original inputs. The initial graph conditions leave 48 eligible sets, 37 excluded by a surviving three-one block. It exhaustively computes all outer formula masks for each of the remaining 11 sets; every case excludes the target. The last singleton case enumerates 381136 complete eleven-leaf masks. Its full stdout records completion after 75.87 seconds, exit zero. This independently avoids relying on the four-variable restriction reduction, but remains an exact finite program check rather than Lean certification.
