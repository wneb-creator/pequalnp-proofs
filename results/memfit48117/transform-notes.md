# Memory transformations for the signed live-wire template

`memfit_transform.py` takes an already generated proof in the merged
`L_meta_40411` family. It does **not** generate the search certificate or establish
that a certificate for one truth table works for another truth table.

The transformations are independently selectable so measurements can isolate
one change at a time:

- `--minimal-imports`: replace the umbrella `Mathlib` import with BitVec and the
  named FinCases, Tauto, and Push tactic modules; retain `PEqualNP.Defs`.
- `--six-input-width`: specialize the generic nine-input, 512-row model to six
  inputs and 64 rows, and shorten concrete signature literals. The script first
  checks that each shortened signature consists of eight repetitions of its
  low 64 bits and that each atlas selects only the first six inputs. This drops
  unused dimensions of the generic model, not actual essential function inputs.
  It also preserves the original packed-table lookup hashes: the repeated
  512-bit signature is the 64-bit signature times `1 + 2^64 + ... + 2^448`.
  Modulo the template's `2^61 - 1` hash modulus, that multiplier is `2396745`.
  Thus `keyWord` uses `(v.toNat * 2396745) % 2305843009213693951` before its
  unchanged polynomial. A core-only typecheck cannot detect an incorrect lookup
  hash; the complete certificate computations still need checking.
- `--chunk-size N`: split each existing kernel-evaluated certificate block into
  blocks of at most N rows, then reconstruct its original Interval declaration
  with balanced applications of the existing `concat` lemma.
- `--split-full-bound`: put the six independent slice computations into separate
  lemmas. Their statements and the original fullBound statement are preserved.
- `--ordinary-decide`: experimental alternative using ordinary `decide` for the
  calculations that previously selected the kernel reducer.

Every transformation requires the fully qualified final posted theorem,
including its proof, to remain byte-identical. Helper-name collisions are refused.
Outputs over the source guard's 512 KiB limit are refused before writing unless
`--allow-oversize` is explicitly given for diagnostics. `--metadata PATH` records
source/output hashes, source sizes, and transformation counts. Lean and the real
repository checker remain the authority on correctness.

Example, from a directory containing a generated proof:

```sh
python3 memfit_transform.py baseline.lean imports.lean --minimal-imports --metadata imports.json
python3 memfit_transform.py baseline.lean width64.lean --six-input-width --metadata width64.json
python3 memfit_transform.py baseline.lean chunk12.lean --chunk-size 12 --metadata chunk12.json
```

`make_prefixes.py` creates self-contained diagnostic prefixes before or after
named declarations, closing any active namespaces. Its `--profiler` option is
for diagnostics only; such output does not satisfy the submission source guard.
The real submitted proof must contain all required declarations in one file.

`analyze_symmetry.py` exhaustively evaluates the specified 64-bit truth table
under all 720 permutations of six inputs. It reports essential inputs, input
orbits, and the automorphism permutations. Optional `--proof` scans count distinct
paired witness rows in an existing certificate; this is only a diagnostic and
does not justify changing witnesses. `symmetry-analysis.json` includes both
48117 and 43022. Both have six essential inputs; 48117 has only the identity
automorphism. Therefore input permutation symmetry does not reduce its six slice
proofs. The 43022 certificate has no duplicate witness row pairs in any atlas.

Current validation: source-contract checks and complete Lean compilation of
the 43022 minimal-import and minimal-import-plus-width64 variants passed.
No claim is made here that a complete 48117 proof has been transformed or checked.
Use the experiment's final validation record for complete build and checker runs.

`reconstruction/slice_transfer.py` is a separate certificate-reuse helper. It preserves an old
five-input Atlas and validates a permutation taking the new cofactor to that
Atlas's unchanged target. Its emitted move list permutes coordinates first and
fixes the new input to zero last, matching `movedRow`'s left-to-right fold.
`--dual` additionally complements the five unfixed inputs and the old target.
The helpers embedded in `reconstruction/slice_transfer_closed_tests.lean.txt`
prove that signed inputs and output complementation preserve the lower bound
in the model with free negation.
It uses the existing `avail_inv` lemma; no new assumption is introduced.

The six actual 48117 transfer implications, including the dual transfer from
37161's fifth slice, checked with Lean in `slice_transfer_closed_tests.lean`.
Those quick tests take the old lower bounds as hypotheses. A separate scratch
bundle was intended to prove all six bounds from the actual old certificates.
Its first two runs failed on old empty-pool structure mismatches; the corrected
bundle was prepared but NOT RUN, and is not included as a validated proof.
The main atlas and final posted statement remain missing. Older empty
auxiliary-pool Atlas extensions require normalization to the template's shape;
a nonempty pool extension cannot be discarded this way.

To reproduce the measured width64 variant, select both `--minimal-imports` and
`--six-input-width`. The width64-only example above is an independent option,
not the complete measured configuration.
