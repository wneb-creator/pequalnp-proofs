# Independent pre-publication review

Reviewer: `checker_review` sub-agent. Scope: report-only artifacts under `results/measured/`, against repository base `902dcb7f9a3c9ca53ae1e1dc6a424a8f82557473`. No new Lean proof or upstream pull request is proposed.

**Verdict: PASS for report-only publication.** This is not a verdict accepting a new gap. The real checker's ACCEPTED verdict applies only to the already merged L-meta-53581 diagnostic control. L-meta-54303's minimum-11 obstruction is mathematical/computational and is not Lean-checked.

## Checks performed independently

- `git status --porcelain` showed only untracked `results/`; `git diff --stat` was empty. Existing Lean, checker, model, definitions, and pinned configuration had no remaining modifications.
- Existing `lean/PEqualNP/Outside/L_meta_53581.lean` equals its HEAD blob byte-for-byte. Its SHA-256 equals the recorded original-source hash. The transformed artifact preserves the entire theorem declaration/proof byte-for-byte and its SHA-256 equals both the transform receipt and the checker's MANIFEST.
- The delivered transform is byte-identical to `cbcca33:results/memfit48117/memfit_transform.py`.
- GNU time logs, JSON receipts, and report agree: direct Lean 3,081,224 KiB / 6.30 s / exit 0; real checker 12,735,808 KiB / 59.29 s / exit 0. Dividing by 1,048,576 gives the reported 2.938 and 12.146 GiB. Checker stdout ends in ACCEPTED for L-meta-53581, with standard axioms and 1,717 rechecked constants.
- Report correctly distinguishes maximum individual-process RSS, potentially double-counted sampled process-tree RSS, and the unusable mixed-workload container cgroup peak. The recorded before/after peak is unchanged and neither snapshot records an OOM kill. No 5.5/6.5 GiB fit or dedicated capped-cgroup run is claimed.
- Exact desk refusals are retained for 19056 and 54303. The excluded 48117 lease has a successful release response. The unrelated pending PR is identified without claiming it belongs to this run. No target lease, target checker acceptance, target submission, or successful new-unit completion is asserted.
- Reviewed the circuit normalization, essential-input argument, four gate-eliminating restrictions, and unique-shared-wire counting argument. The general 1,653-case recurrence covers all normalized circuits with six essential inputs and at most six gates, without relying on the stronger graph-shape pruning used by the smaller supplementary check.
- Copied the two delivered independent small enumerators and witness into a fresh scratch directory, then ran both successfully. Their output JSON matches the retained result and audit exactly except elapsed time. All 1,653 cases exclude target 94; restriction witnesses and all 24 scalar upper-witness evaluations pass. Portability changes resolve companion files relative to `__file__`; no candidate script retains an absolute scratch path.
- The interrupted original 54303 SAT run is labelled interrupted/unknown; no lower bound is inferred from a timeout. Exact finite computation and written mathematics remain explicitly separate from Lean certification.
- Scanned every retained artifact for recognizable GitHub/API token forms, private-key headers, and credentials embedded in URLs, reporting no matches. No credential environment was inspected or copied. This is a bounded content check, not a guarantee concerning arbitrary unknown secret formats.
- Relative Markdown links present at review resolve. Report-only branch publication must remain `origin/pnp/measured-fit`; these artifacts must not be sent as a one-proof upstream PR.

## Documentation corrections verified

1. `candidate/54303-p6-audit.md` now links to the retained `../synthesis/independent-p6-result.json`; the old scratch-relative reference was removed.
2. `candidate/selection-audit.md` is now explicitly marked as the earlier snapshot, superseded by the completed obstruction. Its recommendation now excludes 54303 at the posted ten-gate bound.

Both corrections were independently reread and verified. The additional saved public rows and full cache logs were included in a repeated credential-pattern scan, with no matches. The parent will add final timing and delivery status and regenerate artifact hashes after this review. No rerun of the Lean checker is required for documentation-only changes.

## Final staging addendum

Verified the staged publication contains 90 added files, all under `results/measured/`, and no modifications outside that report directory. The two CSV sample artifacts were changed only from CRLF to LF: their staged original bytes equal the preserved scratch originals, and every parsed CSV row/cell remains identical (66 direct-Lean records and 908 real-checker records, including headers). The report documents that normalization. No measurement, source, or mathematical claim changed. Verdict remains PASS; the parent must restage the normalized CSVs, report, this addendum, and refreshed hash manifest before committing.
