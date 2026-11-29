# Independent final delivery review

Reviewer: patterns sub-agent. Date: 2026-11-29. Reviewed fork-side delivery under `results/compact/` against the task, current CONTRIBUTING.md and earlier independent findings. The reviewed-file hash manifest is `final-reviewed-hashes.json` beside this note; validation's pending review and timing lines are expected to be updated after this review.

## Verdict

**PASS. No blocking correctness issue was found.** Any later search-summary artifact still requires a final read. The selected posted budget is refuted by an independently reviewed ordinary mathematical argument, but no Lean target proof, checker acceptance, checker-fit measurement or Lean-checked refutation is claimed. This accurately reports a failed positive pilot and the false-statement exception.

The requested provenance wording correction in `kissat-setup.txt` is fixed and rechecked: it now names the actual scratch directory and explicitly says setup logs are not bundled. This does not affect solver or mathematical results.

## Source and generator

- The saved statement bytes exactly equal the posted row's statement, and the row's gap/module/file identity matches L-meta-54212. No target Lean file exists, matching the report's no-emission claim.
- The strict supported grammar emits the exact statement rather than reconstructing it. Dimensions are positive, promise domain at most 64 pairs, stride equals the right dimension, mask is within domain and budget at most 32. Unsupported forms fail clearly.
- Lean emitted by the inspected template consists only of the permitted Defs line and one theorem with an explicit circuit, shape simp and kernel decisions. It introduces none of the forbidden Lean constructs, strings, axioms or custom instances. Python strings and ordinary documentation are outside the Lean-file prohibition.
- Scalar verification checks legal operations, fan-in, earlier wires, output including canonical missing-wire false, gate budget and every promise input. Independent edge-case tests were done in the initial review. The target eleven-gate witness was also independently checked with a separate evaluator and is correctly rejected by the generator at budget ten.
- The Z3 encoding returns witnesses only; unknown/unsat encoding failures are not promoted to theorem refutations. The receipt now records synthesis method and solver version. Replay to an existing receipt remains time-dependent but this is explicitly documented to use a new receipt path.
- All Python deliverables pass AST parsing. No repository source/configuration was modified for this research delivery.

## Mathematical result

I reviewed the complete delivered `obstruction.md`, including arbitrary project Circuit normalization at fixed ten-bit input length, all-ten-input necessity, DAG edge/fanout count, read-once biclique lemma, the simplified identity F(h,x)=h OR F(0,x), independence/twins of S and the handwritten four-case induced-P4 argument. No gap found.

The simplification is valid: monotonicity and F(1,0)=1 make F(1,x)=1 identically; splitting on h gives the identity. F(0,x) has outside inputs at most once, while H is read-once on a disjoint support, so the whole formula becomes read-once. This avoids the earlier delicate LCA argument entirely.

I independently enumerated the same 29 eligible supports, supplied separate P4 witnesses, and checked the eleven-gate upper witness on all 24 inputs. I reran delivered `obstruction.py`; its parsed output exactly equals delivered `obstruction.json`. These support ordinary mathematical minimum 11, not a Lean checker verdict. The report makes this distinction prominently.

## Selection, logs and resources

- Independently parsed all 342 refreshed candidate records: exactly one is offerable, L-meta-54212. Recomputed every n*m*gates proxy and confirmed every predicted-RSS field is NA. The report explicitly discloses unavailable old candidates and use of a structural proxy instead of a calibrated RSS prediction.
- Checked every reported GNU-time wall/RSS value against complete saved timing output. Generator elapsed 601.37s and peak 74,576KiB are synthesis metrics only. Preparation exit 0 is clearly separate from the unrun target checker. All three retained Kissat outputs end UNKNOWN; exit 0 is not interpreted as SAT/UNSAT.
- Initial process-leak finding is fixed by unconditional cleanup of the private process group, with a ten-second termination backstop. Smoke-test artifact confirms orphan child is no longer running. Aggregate samples are explicitly qualified as potentially double-counted and not a hard cgroup cap; no false physical-memory-fit claim is made.
- Full target-generator stdout/stderr/time/sample logs are delivered, including empty stdout and the timeout error. Preparation logs show success; no target-build result is fabricated. The absence of `/usr/bin/time` and equivalent GNU binary path are explicit.
- Existing local Markdown links in report, obstruction and pattern note resolve. All delivered files are regular, nonsymlink files and are small enough for this fork-side research delivery.

## Scope and secrecy

Code and artifacts contain no desk mutation, lease acquisition, PR creation or credential handling. A nonprinting credential-pattern scan of all delivered text found no matches. The only built-in generator network read is the fixed pequalnp.com row endpoint, with redirects refused. No unauthorized external write was performed by this reviewer. Delivery of multiple result/script files is expressly requested for the fork-side analysis job; no one-file upstream PR is being opened.

The required sub-agent/timing lines are present in validation.txt, with final timing still to update. Root must stage named files, check git status, commit explicitly, and push only pnp/compact-witness to origin as instructed. This review does not certify actions that have not yet occurred.
