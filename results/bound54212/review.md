# Independent red-team review

Reviewer: `sat_route` sub-agent. Date: 2026-11-29.

**PASS for research delivery to the fork. The repository-checker result is INCONCLUSIVE, and no accepted refutation or upstream PR is approved or claimed.** I independently reviewed the actual staged additions before the requested push. The complete current Lean target builds, but the unchanged verifier stopped at the memory guard before producing a verdict.

Numerical observations below are local checks and are **UNVERIFIED as independently published figures on a rendered public page**; the retained local evidence is their basis.

## Actual staged scope and integrity

The reviewed staged diff contains 155 added files: `lean/PEqualNP/Outside/L_meta_54212.lean` and files only under `results/bound54212/`. No existing upstream file is modified. I retained the complete staged diff in scratch, read its actual Git-index blobs, and confirmed that every staged blob matched its working file at review time. The final change to this review is the only subsequent edit made by me; the root agent must stage it before committing.

The proof is 488,297 bytes, SHA-256 `973fdae678a0302779ca66d71325d2aaa8397070f3a0a1b9cde3319654d46ede`. Its one final theorem is exactly the negation of the archived and saved posted statement. The statement bytes and provenance hash agree. The file is ordinary UTF-8, not executable or a symlink, and below 512 KiB. Its imports are `Mathlib.Data.Finset.Card`, `Mathlib.Tactic.FinCases`, and the permitted `PEqualNP.Defs` root. Helpers are inside the required module-specific auxiliary namespace, every namespace end is named, and the only theorem is last. There are no unproved placeholders, new axioms, native evaluation, strings, compiler commands, custom data types or instances, forbidden options, or numerals longer than twenty digits. The repository format/import guard passed.

All 12 delivered Python programs parse, all 51 JSON files and all JSONL streams parse, and every local Markdown evidence link resolves. All 46 indexed provenance artifacts match their recorded complete uncompressed hashes and sizes. A nonprinting credential-pattern scan over every staged file, including all decompressed gzip artifacts, found zero matches. Generated Python bytecode is not staged.

## Mathematical and computational review

I independently audited the complete semantic reduction. Arbitrary missing or future gate indices read false. Nullary constants, unary copies, duplicate signatures and constant combinations are eliminated without increasing the gate count. Live-set compression retains the needed signatures; its cardinality bound and directed separation invariant justify every prune. Ten unique-separator witnesses force all original inputs to survive initially. The 270-bit layout preserves the promised inputs and encodes all 135 positive/negative row pairs. The final promise bridge is exact.

The external search and certificate generator supply no trusted premise. Each certificate parent covers all actual successors by kernel-checked equality of finite sets; each leaf refutes the bounded search with kernel computation. I independently regenerated the final compact cap-4,000 certificate and verified its byte-exact occurrence in the staged proof: 1,813 cached claims, 1,589 leaves, 107 named signatures, maximum leaf cost 3,990 transitions and 1,249,958 total leaf transitions. The compact generator only abbreviates the proposition and two existing certificate lemmas and removes optional whitespace. Removing the generated certificate blocks makes the original and final surrounding proof bytes identical: all pre-existing semantic helpers, imports, the final statement and upper-bound proof are unchanged.

I independently reran the current C++ search without memoization: no witness, 134,008 calls, 4,240 distinct canonical states and 4,228,212 transitions. The other diagnostic variants are accurately distinguished in `search_variants.md`. The separate 29-support graph check is correctly described as supporting evidence rather than the formal lower-bound proof.

The explicit eleven-gate helper was independently typechecked against the actual updated definitions. A scalar evaluator also checked it against its DNF on all 1,024 ten-input assignments. The report's formula matches it: share `p ∨ s`, form `A ∧ (p ∨ s ∨ u)`, `B ∧ (p ∨ s ∨ t)`, `C ∧ (q ∨ r)` and `D ∧ p`, then combine the four terms by three OR gates. The shared OR, seven term-forming gates and three final OR gates total eleven.

## Builds, verifier faults and measurements

The compact aliases, first fourteen leaf claims and their parent passed an independent Lean sample: exit 0, 19.927753 seconds and 3,389,132 KiB peak child/descendant RSS. The complete final source then passed `lake build +PEqualNP.Outside.L_meta_54212`: exit 0, 920.118933 seconds and 6,632,128 KiB peak RSS. I checked the complete retained output for errors, the explicit successful build lines, metrics and unchanged source hash.

The first real checker run built the original certificate and then faulted because `Batteries.olean` was missing from its full-Mathlib import environment. Later runs stopped at a documented memory guard. Earlier group-wide termination reparented the verifier, so those wrapper RSS values do not establish the killed verifier's peak; the report correctly flags this limitation and retains their cgroup series separately.

The final monitor first terminates the largest-RSS member of its own child process group and lets ancestors reap it. I reviewed this change and its small reaping test; the import diagnostic also exercised it successfully. The final genuine checker run recorded **63.594598 seconds and 6,557,972 KiB peak RSS**, targeted `checklemma`, and used no group-kill fallback. Its complete log says `CHECKER FAULT: the verifier ended without a verdict (exit 143)`. The sampled whole-container unreclaimable estimate reached 7,982,493,696 bytes against a 7.4 GiB guard. This is a guard stop, not a demonstrated hard OOM or proof rejection. Process RSS is the maximum child/descendant value, not a simultaneous aggregate.

The separate import-stage diagnostic completed the statement import and stopped during proof import, but `lean --run` retains an extra frontend environment; the report correctly avoids attributing that exact stage to the linked checker. No diagnostic is presented as an acceptance. The report and `validation.txt` state the final inconclusive result, correct metrics, five sub-agents, elapsed-time measurement, and acknowledged kit message.

## Cache provenance and delivery decision

Cache handling retained genuine pinned artifacts. I reviewed the installation, materialization, compression and restoration programs and their indexed evidence. Hash checks and sealed backing objects preserve bytes; none changes the checker, proof, pins or project source configuration. I directly checked the compressed archive's recorded size and Linux seal mask 15. The refreshed storage record correctly reports the restored holder, 2,835,277,168 bytes of RAM backing, and 419,999,992 bytes materialized to disk. Backing bytes overlap mapped checker RSS and are not added to it. The corrected note distinguishes size-only static-archive removal records from hashed artifacts and distinguishes the cache utility from Mathlib mathematical modules.

The [pinned Lean importer](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Environment.lean), read 2026-11-29, describes private-level importing: “all data is loaded as if no `module` annotations were present in the imports.” Its module loader requires the main, server and private olean parts. The [pinned compacted-region loader](https://github.com/leanprover/lean4/blob/v4.36.0/src/library/module.cpp) falls back to anonymous allocation when a saved mapping address is occupied; this supports the report's expressly tentative memory explanation. Official mimalloc runtime settings were checked against the pinned source and installed executable; their use is disclosed and did not produce a verifier verdict.

The delivery row, updated at 2026-11-29 01:47:53.559 UTC, has the unchanged statement, `reserved=true`, `offerable_now=false`, `held_now=false`, and no supplied refutation twin. The initial withdrawal marker is historical and is not claimed to remain current. The exact refute request acquired no lease. Research delivery on `pnp/54212-bound` is appropriate; an upstream proof PR is not, because no checker acceptance or supplied twin was obtained.
