# Independent search variants

`search_independent.py` exhausts the 1023 nonempty subsets of the ten input vertices, checking the finite graph obstruction from the earlier mathematical argument. It also evaluates a separately written 11-gate circuit on all 24 promised inputs. This program does not formalize the general structural reduction.

`search_live.cpp` performs the separate exact live-signature search over all 24 promised inputs. At each step it combines two live signatures with AND or OR, optionally retaining the operands if allowed by the remaining-gate cardinality bound. It prunes signatures already live and any state failing to separate a positive row from a negative row in the required direction. States are sorted and memoized. The output reports 4240 distinct dead states, 14149 calls, and 217690 transitions. The Lean proof must establish the completeness of these transformations; the external program alone is not a Lean proof.

Two diagnostic variants were generated under `/tmp/oec/pnp-54212-bound/search/`:

- `search_live_nomemo.cpp` deliberately removes both memoization and the already-live-output prune. It records 141554 calls and 4556662 transitions. Its 4325 unique stored states therefore differ from the main search. It tests the larger search space of an earlier Lean implementation.
- `search_live_unsorted.cpp` removes memoization and successor sorting but retains the already-live-output prune. It records 134008 calls and 4228212 transitions. Because order is retained, its 30603 stored state tuples count differently from the 4240 canonical states.

The final Lean computation uses the already-live-output prune and list order inside each bounded search. Its 1,813 adaptive cached claims reuse finite sets of signatures; Lean checks that every ordered successor is covered by a cached set. All 60 first-step successors are included. No solver result is accepted as an axiom.
