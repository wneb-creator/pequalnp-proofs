# Mathematical obstruction for L-meta-54212

This is a mathematical argument with a separately reproducible finite check, not
a Lean-checked refutation. No solver timeout, unsuccessful synthesis, or absence
of a merged witness is used as evidence for the lower bound.

The posted matrix is the 4 by 6 Boolean relation with mask 288361. Write its left
vertices as a,b,c,d and its right vertices as p,q,r,s,t,u (indices 0..3 and 0..5).
Its neighborhoods are:

- a: p,s,u;
- b: p,s,t;
- c: q,r;
- d: p.

Every vertex is nonisolated. No row or column is full. We show that representing
this relation on the one-left/one-right-hot promise requires at least 11 AND/OR
gates of fan-in at most two. An explicit 11-gate circuit is in [upper11-not-a-solution.json](upper11-not-a-solution.json); it does not meet the posted budget.

## 1. All ten primary inputs are necessary

If the indicator for left vertex x is never read, then, for each right vertex y,
the circuit on (x,y) sees all its read left indicators false. Changing to any
other left vertex x' only changes some read indicators from false to true. By
monotonicity, a true entry at (x,y) therefore forces true entries at (x',y) for
all x'. Since x is nonisolated, some y would then have a full column. This is
impossible. The symmetric argument applies to every right indicator, using the
absence of full rows. Hence every one of the ten indicators must be read.

Constants, missing or future wires (which evaluate false), unary copies,
duplicated-input idempotent gates, and gates not feeding the output can be
simplified away without increasing gate count or changing any circuit value on
ten-bit inputs. Input length is fixed throughout this argument; wire numbering
in the project depends on that length.
For a minimum-size nonconstant circuit, we may therefore assume every gate has
two inputs, all of its wires are earlier wires, and every gate feeds the output.
Its output cannot be a primary input, because all ten inputs are necessary.

If there are g gates, the resulting DAG has 10+g vertices and 2g edges, counting
primary inputs as vertices. Every vertex except the output has at least one
outgoing edge. Thus g >= 9. If g=9, every non-output vertex has fanout one, so the
circuit is a read-once formula. If g=10, exactly one wire has fanout two and every
other non-output wire has fanout one.

## 2. A read-once formula gives disjoint complete bipartite components

Consider any read-once AND/OR formula whose represented bipartite graph has no
full row or column. The formula is false on every singleton primary assignment:
otherwise monotonicity would make the corresponding row or column full.

Split the formula at its top OR gates into subtrees rooted at AND gates. There
can be no primary leaf among these top OR summands, since that would give a
positive singleton. Different summands use disjoint primary variables.

For one such AND root, its two children use disjoint sets of primary variables.
On an assignment with exactly two active primary variables, both children can
be true only when each receives exactly one of those variables. Let A and B be
the singleton-positive leaves of the two children. The contribution on the
one-left/one-right-hot promise is exactly

    (A_left × B_right) union (B_left × A_right).

These are two vertex-disjoint complete bipartite graphs, allowing empty parts.
Different top AND summands also have disjoint vertex sets. Consequently the
represented graph is a disjoint union of complete bipartite graphs and isolated
vertices. In particular it contains no induced path on four vertices, equivalently
no 2 by 2 submatrix containing exactly three ones.

Our target has such submatrices, so its circuit cannot have nine gates.

## 3. Consequences of exactly one shared wire

Suppose a ten-gate circuit exists. Let H be its unique fanout-two wire and let S
be the nonempty set of primary variables feeding H. Because there is no other
shared wire, H is a read-once subformula. Its inputs occur nowhere outside this
subformula. The remainder is an outer formula F(z,x), where z denotes H and
occurs exactly twice, and every outside primary variable x occurs once.
All formulas here use AND and OR, have no constants, and are false at all-zero.

First, F(1,0) must be false. If F(1,0)=true, monotonicity gives the Boolean identity

    F(z,x) = z OR F(0,x).

Simplifying F(0,x) produces a read-once formula R on the outside variables, or
constant false. Then H OR R (or just H if R is false) is a read-once formula on
disjoint input sets representing the same circuit function. Section 2 contradicts
the target graph. This argument also gives a circuit with at most nine gates;
it does not require either of the two z-to-root paths to be OR-only.

Second, F(0,e_j) is false for every outside primary variable j. If it were true,
then on any promised input containing j, the actual H value is at least zero
and the outside assignment is at least e_j. Monotonicity would make vertex j's
entire row or column true, contrary to the target.

Now suppose some i in S does not make H true alone. On a promised pair (i,j):

- if j is outside S, the output is F(0,e_j)=false;
- if j is inside S, all outside inputs are zero, and the output is false because
  both F(0,0) and F(1,0) are false.

Thus i would be isolated, impossible. Every i in S therefore makes H true alone.
For a read-once AND/OR formula this implies that every leaf-to-root path consists
only of OR gates: a leaf below an AND would leave that gate's disjoint other
child false on its singleton assignment. Therefore H is exactly OR(S).

Three necessary graph properties follow:

1. S is independent: a promised pair contained in S gives H=true and outside=0,
   hence output F(1,0)=false.
2. Vertices of S on the same side have identical complete neighborhoods. For an
   opposite vertex outside S they give the same outer assignment (z=1,e_j);
   for an opposite vertex inside S both outputs are false.
3. Deleting S leaves a disjoint union of complete bipartite components. Set all
   variables of S to false. The remaining function is F(0,x), which simplifies
   to a read-once formula or false. It has no positive singleton, by the second
   observation above, so the proof in Section 2 applies to its remaining graph.

These are necessary conditions; no sufficiency assertion is needed.

## 4. The target admits no such S

All four left neighborhoods are distinct. The only right twin class of size
more than one is {q,r}. Hence an eligible S contains at most one left vertex,
and its right part is empty, one right vertex, or {q,r}. Independence leaves
exactly 29 nonempty possibilities: ten singletons, fifteen nonedge left/right
pairs, {q,r}, and the three triples {a,q,r}, {b,q,r}, {d,q,r}.

Each leaves a three-one 2 by 2 block. This can be seen without a search:

- If S contains a, independence prevents p or s from being removed. The block
  on rows b,d and columns p,s survives and has three ones.
- If S contains b, the block on rows a,d and columns p,s survives.
- If S contains neither a nor b nor d (so its left part is empty or {c}), use
  rows a,b and columns s,t unless s or t was removed. If either was removed,
  the right part is that singleton, and rows a,d with columns p,u survive.
- If S contains d, independence prevents p from being removed. At least one of
  t,u survives, because they are not twins and cannot both lie in S. Rows a,b
  with columns p and that surviving pendant column form a three-one block.

Thus deleting any eligible S leaves an induced four-vertex path, contradicting
property 3. A ten-gate circuit is impossible. Together with the explicit
11-gate witness, the mathematical minimum is 11, so the posted budget 10 is false.

## Reproducible finite check

`obstruction.py` independently reconstructs the matrix from mask 288361,
checks the nonisolated/non-full conditions, enumerates all 1023 nonempty primary
vertex subsets, filters independence and same-side twins, and records a surviving
three-one block for each of the 29 eligible sets. It verifies only the finite
part of this argument; the general circuit-to-graph reduction above remains a
written mathematical proof, not a Lean theorem.

    python3 -B results/compact/obstruction.py > /tmp/oec/pnp-compact-witness/reproduced-obstruction.json

The delivered [obstruction.json](obstruction.json) includes each surviving block and its four Boolean entries. No SAT
solver is needed for this check.
