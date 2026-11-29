# Measured-fit candidate availability audit

This is the **initial availability screen, before mathematical investigation**.
Its uncertainty about 54303 is superseded by [the completed obstruction](54303-p6-audit.md):
the posted 10-gate bound is false and the mathematical minimum is 11 (not Lean-checked).

No cheap, provable, currently offerable candidate was identified in the earlier compact candidate lists. No lease, proof file, build, or checker invocation was performed by this candidate audit.

Read-only public board: https://pequalnp.com/desk/board, snapshot updated 2026-11-29T00:41:23.465Z. Full response is `board.json`; all count figures below are **UNVERIFIED as independently published page figures**, but are computations over that saved public JSON.

The 342 compact-list rows now divide as follows: 334 absent from the board, 6 blocked by `twin_primary_open`, 1 reserved, 1 with `pr_open`. None is offerable. The prior list accidentally includes some negated twin titles; those must not be treated as positive circuit upper bounds.

The surviving reserved positive row is **L-meta-54303** (4×6 mask 815612, budget 10). Its exact public row is saved in `row54303.json`. It is not withdrawn, but its sketch only supplies 11-gate constructions and reports no 10-gate construction. Therefore it cannot responsibly be recommended as a known-provable unit or selected without further synthesis and desk authorization.

Rows L-meta-21127 and L-meta-54169 are explicitly withdrawn, despite the `/desk/row` response preserving their statement. The reason is that the project's one-second search settles them and they are off general offer, with numbered opposites following where the cap is excluded. This is more than an active-holder or temporary-cap state. Several additional prior rows were queried and retained individually.

All 346 distinct compact/original-watchlist rows failed the existing generator's trivial row/column covers. This is only a failure of that constructive strategy, not evidence of unprovability. An enhanced grouped cover with full row/column promise simplification likewise found no witness for the 342 compact rows. No SAT solver was available or run; no failed search is described as a refutation.

The board has no offerable warmup positive units and no offerable positive one-a-side/one-hot/two-hot compact witness entries. All 317 offerable positive 'A step toward' entries belong to substantial circuit-lower-bound or circuit-search families (G11, Fano/order3/order4 incidence, cubic deletion, C4-free two-levelization). Representative exact rows were read: 8499, 8573, 17420, 17729, 8275, 8067, 8217, 7929, 7959, 4123. None was a small immediate combinatorial helper. These rows remain possible research targets, not confirmed cheap candidates.

Recommended next action: refresh availability after cheap positive units are posted again; require a concrete witness at the exact posted budget before selection. The later obstruction excludes 54303 at its posted size. Avoid both 54212 and 54303 at 10 gates, and oversized universal six-input replacement units.
