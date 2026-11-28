# Exploratory memory-fit shortlist

Use **min_zero_cofactor_dnf_literals ≤ 10 OR maximal_false ≤ 7** as a low-confidence positive screen for the six-input monotone template family. This gives **79 predicted yes**, **4 reported no**, and **209 unsure** among the **292 open gaps** in the archived inventory; it does **not** establish that any new candidate fits the requested approximately 6.5 GB / 20-minute checker budget.

All derived figures in this report and the TSVs are **UNVERIFIED as independently published measurements**: they are deterministic calculations from the archived public inventory and pinned Lean source, independently cross-checked locally. Memory figures and predictions are **UNVERIFIED** because no memory benchmark ran here. Published acceptance, source-derived certificate sizes, user-reported failures, and predictions are separate kinds of evidence.

The inventory was read from [gaps.json](https://data.pequalnp.com/data/desk/gaps.json) on 2026-11-28; its `updated_at` is `2026-11-28T20:55:01.205Z` and `desk_read_at` is `2026-11-28T20:55:01.378Z`. The browser could not render that JSON endpoint, but a direct read succeeded and its complete SHA-256 is recorded in `snapshot.json`. GitHub redirects the requested `brilliant-hq/pequalnp-proofs` repository to `open-goat/pequalnp-proofs`. The pinned upstream commit is `c1e93bb72335aa515f97fcf8bbd10142842284cc`.

The exact inventory selection is a statement starting with `∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6` and containing `Monoton`. Every matching open record is included, even when held or not currently offerable. All have inventory `weight = 50`, used as points; this is an advertised weight, not a promise of an award. All computed functions are monotone and depend on all six inputs. No leases were requested or held.

## Rule and definitions

Interpret the truth table as the unsigned integer `T = HI * 2^32 + LO`, with `f(x) = (T >> x) & 1`. The assignment integer uses input `i` as bit `i`, exactly as in the posted statement.

- `popcount`: number of true assignments among the 64 inputs.
- `minimal_true`: number of true assignments with no strictly smaller true assignment under bitwise inclusion.
- `dependencies`: number of input positions whose flip changes at least one output.
- `maximal_false`: number of false assignments with no strictly larger false assignment.
- `zero_cofactor_dnf_literals[i]`: sum of the Hamming weights of the minimal true assignments of `f` with bit `i` equal to zero. These are exactly the terms of the irredundant monotone DNF for `f[x_i = 0]`, with input `i` omitted. This is a literal count, not a truth-table popcount, gate lower bound, or certificate size.
- `min_zero_cofactor_dnf_literals`: minimum of those six literal counts.

Classification, in order:

1. The four owner-reported failed attempts, 41134, 44834, 47443, and 47479, receive `no`, with evidence explicitly marked user-reported and memory unverified.
2. Other gaps satisfying the positive screen receive `yes`, with low confidence and no measured peak memory.
3. All other gaps receive `unsure`. Failing the screen is not evidence that a function cannot fit, or that another proof strategy cannot succeed.

This screen was chosen after examining 46 numeric features. It is an exploratory rule fitted to this evidence, not a calibrated model or a proof of a memory bound. The DNF/cofactor features have a connection to the restrictions used in the certificates, but no causal implication from these thresholds to Lean peak memory was established.

## Evidence and limitations

The pinned source census found 405 files declaring `SBf`. Of these, 196 prove the exact six-input statement family and occur in the inventory's checked list; the other 209 concern a different family. Of the 196, 195 use six `s` atlases plus a combined `gb` atlas, while 43706 uses ten `b` atlases and an `inner` atlas. These are **related** template proofs, not 196 identical copies of 40411.

Among the 195 six-slice proofs, 33 share 40411's source prefix before `def SBf` after module-name normalization and removal of full-line comments, blank lines, and trailing whitespace. There are six such prefix groups. The shared prefix is stronger evidence of similarity, but does not establish identity of checker helpers after `SBf`. `known.tsv` records prefix fingerprints and distinguishes these cases. All 195 related six-slice examples, including the 33 matching prefixes, satisfy the rule; the custom 43706 proof also satisfies it. All four reported failures fail it. These are in-sample agreements, not independently measured memory accuracy.

Computed named-case evidence (**UNVERIFIED as published measurements**):

| Gap | HI | LO | Popcount | Minimal true | Dependencies | Maximal false | Min zero-cofactor DNF literals | Evidence |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| 40411 | 4276809448 | 4209682600 | 39 | 8 | 6 | 8 | 10 | checked source; owner-reported fit |
| 40441 | 4276809448 | 4243120352 | 38 | 9 | 6 | 7 | 11 | checked source; owner-reported fit |
| 43022 | 4276677352 | 4004022408 | 33 | 8 | 6 | 10 | 10 | checked source; owner-reported fit |
| 43706 | 4276809440 | 4276807840 | 39 | 10 | 6 | 8 | 10 | checked source; different certificate layout |
| 41134 | 4276808936 | 4209567912 | 38 | 9 | 6 | 8 | 11 | owner-reported failure |
| 44834 | 4277074624 | 4238379136 | 32 | 10 | 6 | 10 | 15 | owner-reported failure |
| 47443 | 4008241312 | 3936413824 | 28 | 10 | 6 | 11 | 11 | owner-reported failure |
| 47479 | 4008241320 | 3969951872 | 28 | 10 | 6 | 11 | 11 | owner-reported failure |

In particular, 40441 and 41134 have the identical requested feature triple `(38, 9, 6)`. Therefore **no rule based only on popcount, minimal-true count, and dependency count can separate even the named examples**. All open functions depend on six inputs, so support size provides no ranking here.

Two simpler screens were considered and rejected as complete separators. `minimal_true ≤ 8` selects 23 open gaps but misses 23 of the merged examples. `minimal_true ≤ 8 OR maximal_false ≤ 7` selects 29 and misses same-layout merged proofs 40914, 43576, and 45010, as well as custom-layout 43706. They remain possible narrower shortlists, not established memory rules.

Sensitivity of the chosen form (**UNVERIFIED predictive figures; computed in-sample**):

| DNF threshold | Maximal-false threshold | Related six-slice examples selected / 195 | Reported failures selected / 4 | Open gaps satisfying screen |
|---:|---:|---:|---:|---:|
| 9 | 7 | 191 | 0 | 58 |
| 10 | 6 | 193 | 0 | 74 |
| **10** | **7** | **195** | **0** | **79** |
| 10 | 8 | 195 | 1 | 107 |
| 11 | 7 | 195 | 3 | 116 |

Three of the four failures sit immediately above the selected DNF threshold. A retrospective check withholding 40411, 40441, and 43022 still selects the unique thresholds `(10, 7)` for this fixed rule form on the other 192 related six-slice proofs and four failures; the three withheld examples pass. Restricting that exercise to the remaining 30 matching-prefix proofs permits `(9, 7)`, `(10, 6)`, or `(10, 7)`, so that narrower sample does not uniquely identify the thresholds. Feature selection had already seen the full data, so this is threshold stability, not an independent holdout evaluation. Only four negatives, related proofs, differing certificate implementations, and unknown historical resource caps keep confidence **low**.

## What the table sizes establish

`tables.tsv` records actual source-derived atlas row counts, literal definition lines, and UTF-8 bytes for the merged proofs. A row count is the sum of the explicit cases of the atlas's `N` function. A definition block runs from its first prefixed declaration through its `Atlas` declaration, excluding following proof blocks; the reproducer defines the exact boundaries. Packed hexadecimal declarations can encode many rows on one line, so line count is not a good substitute for row count or reduction cost.

Named source sizes (**UNVERIFIED as published memory measurements; directly counted from pinned files**):

| Gap | s0…s5 rows | s0…s5 definition lines | Sum of slice rows | Combined rows | Combined definition lines | Whole-file lines |
|---|---|---|---:|---:|---:|---:|
| 40411 | 5, 209, 22, 209, 166, 209 | 36, 48, 48, 48, 54, 48 | 820 | 9,317 | 294 | 3,499 |
| 40441 | 286, 145, 1,178, 2,533, 9, 166 | 54, 48, 64, 69, 42, 54 | 4,317 | 2,378 | 174 | 3,335 |
| 43022 | 23, 1,568, 287, 287, 288, 286 | 57, 79, 64, 64, 64, 64 | 2,739 | 5,176 | 312 | 3,596 |
| 43706 | NA: ten b0…b9 tables | NA | NA | 9,235 (`inner`) | 395 | 3,864 |

The combined atlas often exceeds all six slices together. Its branching, pruning, packed representation, and the kernel's verification of blocks matter in addition to input combinatorics. The reference 40411 proof checks row blocks of up to 96 using `decide +kernel`. Smaller slice tables alone cannot certify that the combined check fits.

The failed generated files were not available locally, in upstream main, or on fork branches named for those gaps. A fully paginated fork census found 465 branches and none named for the four failures. The generated template source is unavailable to this analysis for all 292 candidate files, including the four reported attempts. Their actual `s0..s5` sizes are therefore **NA / UNVERIFIED: generated source unavailable**, never zero or an asserted size estimate.

Even exact cofactor matching does not determine the generated size: merged 15759's `s2` and 43022's `s2` have the same target, active-variable mask, and lower bound, yet 286 versus 287 rows. As another caution, each zero-cofactor of reported failure 44834 matches an existing slice up to input permutation whose certificate has only 101 rows; those transplant proxies are not the missing failed file's actual sizes, and say nothing conclusive about its combined atlas. No table-size threshold separating failures was established.

## Public checks and unavailable baseline

Public pages were read on **2026-11-28**. [PR 51489 for 43022](https://github.com/open-goat/pequalnp-proofs/pull/51489) says **“ACCEPTED (checker exit 0)”** and is merged. [PR 51601 for 43706](https://github.com/open-goat/pequalnp-proofs/pull/51601) is also merged. These confirm submission outcomes, not peak RSS under the present budget.

[PR 53464 for another contributor's 41134 proof](https://github.com/open-goat/pequalnp-proofs/pull/53464) says **“ran past the time limit of 20 minutes”** and **“FAULT (checker exit 124)”**. Its source has a different construction without these `s` atlases. That independently confirms a timeout for that attempt, **not** the owner's reported “combined lower-bound check exceeded 16 GiB” for a different generated proof. All four memory-failure reports remain **UNVERIFIED: owner-provided, corresponding logs unavailable**.

The optional 43022 `/usr/bin/time -v` baseline was **not run**. Contrary to the setup description, this container has no discoverable `lake`, `lean`, or `elan`, no prebuilt `lean/.lake/packages/mathlib` or `lean/.lake/build`, and no `/usr/bin/time`; exact documented executable locations were checked without traversing the home directory. The repository checker requires the missing prebuilt Mathlib object before checking a file. No Lean toolchain was installed and no Mathlib source build was attempted. Peak RSS, elapsed checker time, and compliance with approximately 6.5 GB are **UNVERIFIED: benchmark prerequisites absent**. This environment limitation is not a verdict on any proof.

## Files and reproduction

- `candidates.tsv`: every matching open gap, its points, HI/LO, computed features, availability, explicit unknown generated-table sizes, and yes/no/unsure classification.
- `known.tsv`: all 196 merged template examples plus the four reported failures, with provenance, source sizes, and prefix fingerprints.
- `tables.tsv`: per-atlas observed rows/lines/bytes, including 43706's differently named atlases.
- `snapshot.json`: filtered inventory, snapshot metadata, complete-download hash, checked-source provenance, and pinned source hashes.
- `reproduce.py`: offline feature extraction and deterministic TSV regeneration from that snapshot and the pinned source files; it does not invoke Lean.
- `validation.txt`: execution checks, independent review, scope, timing, and limitations.

The shortlist is ordered by points descending, then `offerable_now = true` first, then numeric gap ID ascending. Only **10 of the 79** predicted-yes gaps are offerable in this snapshot; most others already have a public PR or a holder. Its first ten are **L-meta-47066, L-meta-48069, L-meta-48089, L-meta-48117, L-meta-48553, L-meta-48717, L-meta-48825, L-meta-48827, L-meta-48831, and L-meta-49449**, all **50 points** and offerable in the snapshot. Availability is a separate column and can change; the inventory was not filtered to offerable gaps.

Treat these as the next functions to measure with the actual generator and checker. There are **zero newly memory-verified candidates** in this analysis. This branch contains analysis only, with no proof changes, desk actions, or pull request.
