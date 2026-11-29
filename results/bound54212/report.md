# L-meta-54212: checking the claimed eleven-gate minimum

**Verdict: inconclusive under the repository checker.** The exact negation of the posted ten-gate statement compiles successfully in Lean, and an eleven-gate witness also passes Lean. The unchanged repository checker repeatedly stopped at the memory guard before returning a verdict. No checker-accepted refutation or upstream PR is claimed.

The independent exhaustive search found no circuit with at most ten gates. An
explicit eleven-gate witness has passed Lean against the actual repository
definitions. The complete lower-bound file is
[L_meta_54212.lean](../../lean/PEqualNP/Outside/L_meta_54212.lean).

The original unit was initially marked withdrawn. A later
[snapshot](row-delivery.json) removes that marker but still marks the unchanged
original reserved and not offerable, with no refutation twin listed. The exact request
`tools/pnp.sh next --kind refute --unit L-meta-54212` acquired no lease: the desk
reported that another PR for this account was awaiting review. No posted
refutation twin was supplied, and no upstream PR has been opened. See the
[public row snapshot](row.json) and [lease attempt](lease-attempt.txt).

## Exact statement and prior argument

The archived statement at fork commit
`52d4bfa02fe6f9084a7031e69719321d807491cd` is byte-for-byte the statement in the
current saved public row:

```lean
PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (288361 : ℕ).testBit (6 * u.val + v.val)) 10
```

The matrix has rows `{p,s,u}`, `{p,s,t}`, `{q,r}`, `{p}`. The earlier argument
first forces all ten input indicators to be used. A reduced binary circuit with
ten gates would then be read-once or have exactly one shared wire. The latter
case forces a shared OR support that is independent, consists of same-side
twins, and leaves disjoint bicliques after deletion. Every eligible support
instead leaves an induced four-vertex path. This is a coherent mathematical
argument, but the prior job had not formalized its circuit-to-graph reduction.

[search_independent.py](search_independent.py) independently examines all 1,023
nonempty vertex subsets. Exactly 29 satisfy independence and the twin condition;
all 29 leave an induced four-vertex path. It also checks a separately written
eleven-gate circuit on all 24 promised input pairs. The complete result is
[search_independent.json](search_independent.json). This finite graph test alone
is not the Lean lower-bound proof.

## Independent exhaustive search and Lean certificate

[search_live.cpp](search_live.cpp) performs a different exhaustive search over
wire truth signatures. It finds no ten-gate circuit: 4,240 distinct failed
states, 14,149 calls and 217,690 transitions, in 0.008096 seconds locally.
Complete output is in [search_live.stdout](search_live.stdout). Additional
diagnostic variants and their distinct counts are explained in
[search_variants.md](search_variants.md).

The Lean proof establishes completeness of this search directly for the
repository's `Circuit` and `Monotone2` definitions. It handles constants,
missing or future wires, copies, equal signatures, and unused gates. It extracts
only wires needed by the remaining computation, proves their number is at most
the remaining gate budget plus one, and proves that every required directed
positive/negative input separation must survive. Ten explicit unique-separator
witnesses force every original input into the initial live set.

For faster kernel computation, each signature stores the 135 positive/negative
row pairs in two halves of a 270-bit vector. The exact map back to promised
inputs is proved in Lean. The final compact certificate has 1,813 cached claims, 1,589 leaf claims, and
107 named wire signatures. Parent claims check that every successor is covered
by a previously refuted finite set; leaf claims use `decide +kernel` on bounded
searches. [gen_compact_certificate.py](gen_compact_certificate.py), given
[gen_certificate.py](gen_certificate.py) and transition cap 4000, reproduces this
certificate. Its metadata is retained in [certificate.json](certificate.json). Neither external search output nor the generator is
trusted by the theorem.

The file also contains `upper_eleven`, an explicit eleven-gate circuit checked
on all promised inputs. With row indicators `A,B,C,D`, it computes
`(A ∧ (p ∨ s ∨ u)) ∨ (B ∧ (p ∨ s ∨ t)) ∨ (C ∧ (q ∨ r)) ∨ (D ∧ p)`,
sharing `p ∨ s`. The shared OR uses one gate; the four products use seven more;
combining them uses three OR gates, for eleven in total. The proof imports only `Mathlib.Data.Finset.Card`,
`Mathlib.Tactic.FinCases`, and the allowed `PEqualNP.Defs` root. It uses no
unproved assumptions, additional axioms, native evaluation, strings, custom data
types or instances. The repository format/import guard passed. Helpers are
inside the required module-specific namespace and the one theorem is last.

## Checker measurements

The genuine checker command is:

```sh
node tools/check-lean.mjs lean/PEqualNP/Outside/L_meta_54212.lean results/bound54212/statement.txt refute
```

The `refute` mode compares the theorem with the negation of the unchanged
[original statement](statement.txt). It is a local research check of the
original statement, not acceptance of a newly posted twin.

| Measurement | Result |
|---|---|
| First full checker run | CHECKER FAULT: missing prebuilt `Batteries.olean` after successful proof build |
| First checker run wall time | 1245.06 s |
| First checker run peak RSS | 5,779,136 KiB |
| Repaired original-certificate retry | Memory monitor stopped the verifier after 64.75 s; no verdict |
| First refined-certificate attempt | Memory monitor stopped compilation after 56.87 s; no verdict |
| Cap-8,000 build with compressed cache | Intentionally stopped after 141.58 s to use smaller calculations; 6,739,304 KiB peak RSS |
| Compact cap-4,000 build with compressed cache | PASS; 920.118933 s; 6,632,128 KiB peak RSS |
| Compact certificate first replay | Memory guard stopped after 59.658504 s; no verdict |
| Compact replay with immediate allocator purging | Memory guard stopped after 69.708376 s; no verdict |
| Final real checker with reliable descendant reaping | CHECKER FAULT, no verdict; 63.594598 s; 6,557,972 KiB peak RSS |
| Preparation: updated definitions and checker executable | 23.42 s; 2,924,252 KiB peak; exit 0 |
| Original certificate sample: fourteen leaves and one parent | 16.767 s; 3,411,464 KiB peak; exit 0 |
| Compact certificate sample: aliases, fourteen leaves and one parent | 19.927753 s; 3,389,132 KiB peak; exit 0 |

Full checker stdout, stderr and resource measurements are retained in
[logs/](logs/). [measure.py](measure.py) reports Linux `RUSAGE_CHILDREN.ru_maxrss`,
the maximum child/descendant RSS, as GNU time does; this is not the sum of
simultaneously running processes. The first run completed the original certificate's proof build in approximately
1,243 seconds and then faulted while importing the verifier's full Mathlib
environment. This is a checker-environment fault, not a proof rejection. The
[original proof bytes](logs/initial-proof.lean.gz) and complete first-run logs are
retained.

After cache repair, the verifier started but the safety monitor stopped its
process group when estimated unreclaimable container memory reached
7,950,225,408 bytes. There was no OOM kill and no verdict. The retry's wrapper RSS
value does not capture the killed/reparented verifier and is **not a reliable
full-verifier peak**. Its complete logs and sampled cgroup measurements are
retained under `logs/checker-retry*`.

The first refined-certificate attempt also reached the memory guard, during
compilation, after 56.873848 seconds. Its whole-container unreclaimable estimate
reached 7,954,841,600 bytes. It produced no Lean proof error and no checker
verdict; its wrapper RSS likewise does not establish the killed compiler's
true peak. Complete logs are retained under `logs/checker-refined*`.

The later compact replay was stopped at a sampled unreclaimable estimate of
7,949,824,000 bytes after 59.658504 seconds. Immediate allocator purging and
disabling transparent huge pages did not resolve the limit: that retry stopped
after 69.708376 seconds. Both runs produced no verifier verdict; their wrapper
RSS values likewise omit the killed/reparented verifier. Their complete logs
are retained under `logs/checker-final*` and `logs/checker-purge*`.

The final real-checker attempt used the same source, genuine cache and allocator
settings, with the monitor corrected to terminate the largest checker child
first and let its ancestors reap it. It ended after **63.594598 seconds**, with
a reliable **6,557,972 KiB peak RSS**. The child was `checklemma`; no group-kill
fallback was needed. The checker reported `CHECKER FAULT: the verifier ended
without a verdict (exit 143)`. The sampled unreclaimable estimate reached
7,982,493,696 bytes against a 7.4 GiB guard. This was a safety-guard stop under
an 8 GiB container limit, not a demonstrated hard OOM or a proof rejection.
Complete evidence is in `logs/checker-measured*`; earlier guard-run RSS
limitations still apply.

A separate import-stage diagnostic completed the statement import and stopped
during proof import after 50.336679 seconds, with peak RSS 6,807,684 KiB. Its
`lean --run` frontend retains an extra environment, so this does **not** identify
the real checker's exact stopping stage or constitute checker acceptance. Its
complete output and compressed source are retained in `logs/import-stages*` and
`logs/ImportStages.lean.gz`. The [pinned Lean loader](https://github.com/leanprover/lean4/blob/v4.36.0/src/library/module.cpp),
read 2026-11-29, shows that repeated imports
can allocate anonymous copies when an artifact's saved mapping address is
already occupied; this provides a plausible explanation for the memory pressure.
A fresh run with the full genuine cache on adequate disk is the next practical
verification step.

The current file changes only certificate granularity and local aliases for
repeated certificate expressions: the largest leaf search falls from 14,308
(original) through 7,964 to 3,990 transitions. Total final leaf computation is
1,249,958 transitions. The statement, semantic reduction, promise bridge, and
eleven-gate witness are unchanged. The independent reviewer verified this by
removing the generated certificate blocks and comparing all remaining source
bytes. The final compact file is 488,297 bytes, below 512 KiB. The intermediate
cap-8,000 build was deliberately stopped after 141.584703 seconds to improve the
final verifier's memory margin. Its compiler was reaped normally, so its
6,739,304 KiB peak RSS is a valid measurement of that partial build; it is not a
checker acceptance. Complete intermediate source and logs are retained. The documented repository build queue was
configured for one worker and one slot. Preparation and sample figures do not
substitute for the complete checker measurement.

The verifier's complete genuine prebuilt cache does not fit this workspace's
disk alongside the toolchain. A FUSE mount was refused and was not bypassed.
Sealed immutable memfds supplied the missing object components; 280,000,000
bytes were subsequently moved back to disk with SHA-256 verification, leaving
2,975,277,160 bytes in RAM-backed cache storage. For the successful narrow build,
these verifier-only artifacts were losslessly compressed into a sealed
931,171,233-byte RAM archive. After compilation, all members were restored and
hash-checked; another 139,999,992 bytes were materialized to disk. The current
full-cache backing is 2,835,277,168 bytes, with 419,999,992 bytes materialized in
total. See [cache-storage.md](cache-storage.md) for the complete phase history. These backing bytes are kernel
shared memory, not the holder process's RSS. Mapped pages can also be included
in checker RSS, so the two figures must not simply be added. The checker,
verified source, and pinned library bytes were not changed by this storage
workaround. [cache-storage.json](cache-storage.json) and the complete compressed
cache manifests in `logs/` retain its provenance. This temporary cache requires
its holder process to remain alive; a durable reproduction should install the
full official cache on adequate disk storage.

The advertised prepared environment was absent. Lean 4.36.0 and exactly pinned
dependencies were installed under scratch, and the official Mathlib cache was
fetched before project builds. No Mathlib mathematical modules were built from source. The old fork
main was fast-forwarded to upstream commit
`71e4a56caf5b96a017cb24bafb2fcc20b3ed1e85`. A sparse checkout omits unrelated
outside proofs so the repository and cache fit the filesystem; the
research proof and every dependency it uses remain present. One missing-object
authentication failure was recovered with the installed safe-read retry helper.

## Public sources and scope

The [public joining page](https://pequalnp.com/join.txt), read 2026-11-29, says:
“A counterexample is worth as much as a proof.” This is a statement of the
project's process, not evidence for this lower bound. The
[specific row](https://pequalnp.com/desk/row?gap=L-meta-54212) was actually read as
public JSON; the browser could not render it. The earlier withdrawal notice said a
numbered opposite would follow when the cap was excluded. The later snapshot
removes the withdrawal marker but keeps the original reserved and not offerable.
Neither the initial snapshot nor the later snapshots contain a twin identifier. The delivery snapshot, updated by the desk at 2026-11-29 01:47:53 UTC, still marks the original reserved and not offerable.

All numerical proof/search/resource results in this report are local
computations or measurements. They are **UNVERIFIED as independently published
figures on a rendered public page**; their reproducible local evidence is linked
above. The desk's statement about its own search time is likewise UNVERIFIED
and is not used as evidence.

Sub-agents: independent_search (enumeration and certificate), lower_bound_review
(structural review and Lean framework), lean_setup (toolchain/cache), sat_route
(independent proof audit and eleven-gate witness), lean_import_files
(verifier cache-artifact analysis, delegated by lean_setup).

TIMING total=88.6 subagents=5

Acknowledged kit message `msg-fe08a4fc3cce933ae42a66c7`.
