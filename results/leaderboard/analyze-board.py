#!/usr/bin/env python3
"""Classify a saved public /desk/board response; never leases or contacts the desk."""
import argparse
import collections
import csv
import hashlib
import json
import re
import statistics
from pathlib import Path


PAIR = re.compile(r"The two-lit function of the graph H on (\d+) points with mask (\d+) on shared wires has an (AND/OR(?:/NOT)?) circuit of fan-in two with at most (\d+) gates")
BIP_MONO = re.compile(r"One-a-side promise: the (\d+) by (\d+) bipartite graph with mask (\d+) has a fan-in-two AND/OR circuit of at most (\d+) gates")
BIP_GEN = re.compile(r"The (\d+) by (\d+) bipartite graph with mask (\d+) is represented on the one-a-side promise by an AND/OR/NOT circuit of fan-in two with at most (\d+) gates")


def classify(g):
    title = g["title"]
    m = PAIR.fullmatch(title)
    if m:
        n, mask, basis, gates = m.groups()
        n, gates = int(n), int(gates)
        return ("two_lit_general_upper" if basis.endswith("NOT") else "two_lit_monotone_upper",
                n, n, gates, int(mask), n * n)
    for pattern, family in [(BIP_MONO, "bipartite_monotone_upper"), (BIP_GEN, "bipartite_general_upper")]:
        m = pattern.fullmatch(title)
        if m:
            a, b, mask, gates = map(int, m.groups())
            return family, a, b, gates, mask, a * b
    if "for the monotone six-input f with table" in title:
        return ("mono6_replacement_negative" if title.startswith("False:") else "mono6_replacement_positive", 6, "NA", "NA", "NA", 64)
    if title.startswith("At fan-in two, one NOT gate saves nothing on edges"):
        return "graph_one_not_no_advantage", "NA", "NA", "NA", "NA", "NA"
    if title.startswith("Can one NOT gate shorten edge detection on"):
        return "graph_one_not_advantage", "NA", "NA", "NA", "NA", "NA"
    if "A step toward:" in title:
        return "structural_reduction_subgoal", "NA", "NA", "NA", "NA", "NA"
    return "other_" + g["id"].split("-")[1], "NA", "NA", "NA", "NA", "NA"


def tsv(path, fields, rows):
    with path.open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=fields, delimiter="\t", lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("board", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--step-status", type=Path, action="append", default=[],
                   help="Saved read-only /desk/step JSON; annotate newer state without changing the historical board census")
    p.add_argument("--latest-board", type=Path,
                   help="Annotate watchlist availability from a newer complete board, retaining the original ranking and census")
    args = p.parse_args()
    raw = args.board.read_bytes()
    board = json.loads(raw)
    assert isinstance(board, dict) and isinstance(board.get("gaps"), list)
    assert board["open_gaps"] == len(board["gaps"])
    ids = [g["id"] for g in board["gaps"]]
    assert len(ids) == len(set(ids))
    rows = []
    groups = collections.defaultdict(list)
    for g in board["gaps"]:
        assert isinstance(g["points"], (int, float)) and isinstance(g["offerable"], bool)
        family, a, b, gates, mask, cases = classify(g)
        proxy = cases * gates if isinstance(gates, int) else "NA"
        row = dict(gap=g["id"], family=family, points=g["points"], offerable=str(g["offerable"]).lower(),
                   reason=g.get("reason", "offerable"), a=a, b=b, gates=gates, mask=mask,
                   ordered_cases=cases, gate_eval_proxy=proxy,
                   conditional_points_per_1000_gate_evals=round(1000 * g["points"] / proxy, 4) if isinstance(proxy, int) and proxy else "NA",
                   expected_accept_probability="NA", expected_seconds="NA", peak_rss_gb="NA",
                   expected_points_per_second="NA", expected_points_per_gb="NA",
                   updated_at=board["updated_at"], title_sha256=hashlib.sha256(g["title"].encode()).hexdigest(),
                   verification="UNVERIFIED: live public JSON read; aggregate/family inference not confirmed on rendered page")
        rows.append(row)
        groups[family].append(row)
    args.out.mkdir(parents=True, exist_ok=True)
    tsv(args.out / "open-gap-inventory.tsv", list(rows[0]), rows)
    calibration = {}
    calibration_path = args.out / "family-census.tsv"
    if calibration_path.is_file():
        with calibration_path.open(encoding="utf-8") as f:
            calibration = {r["family"]: r for r in csv.DictReader(f, delimiter="\t")}
    calibrants = {
        "two_lit_general_upper": "six_input_one_two_hot_upper",
        "bipartite_monotone_upper": "bipartite_representation_upper",
        "bipartite_general_upper": "bipartite_general_circuit_upper",
        "mono6_replacement_positive": "six_input_monotone_comparison",
        "graph_one_not_no_advantage": "edge_one_not_elimination",
        "other_lib": "other_lib", "other_clb": "other_clb", "other_pcx": "other_pcx",
    }
    families = []
    for family, group in sorted(groups.items()):
        points = sorted(r["points"] for r in group)
        cohort = calibrants.get(family, "NA")
        cal = calibration.get(cohort, {})
        families.append(dict(family=family, listed=len(group), offerable=sum(r["offerable"] == "true" for r in group),
                             points_min=points[0], points_median=statistics.median(points), points_max=points[-1],
                             listed_points=sum(points),
                             merged_calibration_cohort=cohort,
                             merged_calibration_files=cal.get("proof_modules", "NA"),
                             merged_calibration_median_bytes=cal.get("median_bytes", "NA"),
                             cost_estimate="finite_witness_proxy_only" if family.endswith("_upper") else "NA",
                             seconds="NA", peak_rss_gb="NA", points_per_second="NA", points_per_gb="NA",
                             reasons=json.dumps(dict(collections.Counter(r["reason"] for r in group)), sort_keys=True),
                             verification="UNVERIFIED: classified from public board titles; no complete gaps.json or timing/RSS calibration"))
    tsv(args.out / "families.tsv", list(families[0]), families)
    # A conditional watchlist, not a claim that twenty cheap gaps are currently available.
    # Pending PRs, paused gaps, and other refusal states are not queued as future targets.
    eligible = [r for r in rows if r["family"].endswith("_upper") and r["reason"] in ("offerable", "at_cap")]
    eligible.sort(key=lambda r: (r["offerable"] != "true", -r["conditional_points_per_1000_gate_evals"], r["gap"]))
    watch = [dict(watchlist_order=i+1, availability="snapshot_offerable" if r["offerable"] == "true" else "blocked_at_cap", **r)
             for i, r in enumerate(eligible[:20])]
    overrides = {}
    for path in args.step_status:
        step = json.loads(path.read_text())
        assert isinstance(step, dict) and isinstance(step.get("gap"), str)
        overrides[step["gap"]] = step
    for row in watch:
        step = overrides.get(row["gap"], {})
        row["later_step_state"] = step.get("state", "NA")
        row["later_step_reason"] = step.get("reason", "NA")
        if step.get("reason") and step["reason"] != "offerable":
            row["availability"] = "later_lookup_" + step["reason"]
    latest_meta = None
    if args.latest_board:
        latest_raw = args.latest_board.read_bytes()
        latest = json.loads(latest_raw)
        assert isinstance(latest, dict) and isinstance(latest.get("gaps"), list)
        assert latest["open_gaps"] == len(latest["gaps"])
        by_id = {g["id"]: g for g in latest["gaps"]}
        for row in watch:
            g = by_id.get(row["gap"], {})
            row["latest_board_updated_at"] = latest["updated_at"]
            row["latest_offerable"] = str(g.get("offerable", False)).lower()
            row["latest_reason"] = g.get("reason", "offerable" if g.get("offerable") else "absent_from_board")
            row["latest_points"] = g.get("points", "NA")
            row["availability"] = "latest_board_" + row["latest_reason"]
        latest_meta = {"updated_at": latest["updated_at"], "sha256": hashlib.sha256(latest_raw).hexdigest(),
                       "raw_bytes": len(latest_raw), "rows": len(latest["gaps"]),
                       "offerable": sum(g["offerable"] for g in latest["gaps"]),
                       "watchlist_offerable": sum(r["latest_offerable"] == "true" for r in watch),
                       "ranking": "Original snapshot order retained; latest state overrides earlier availability."}
    tsv(args.out / "candidates.tsv", list(watch[0]), watch)
    meta = {"source_url": "https://pequalnp.com/desk/board", "updated_at": board["updated_at"],
            "sha256": hashlib.sha256(raw).hexdigest(), "raw_bytes": len(raw), "rows": len(rows),
            "offerable": sum(g["offerable"] for g in board["gaps"]), "family_count": len(families),
            "watchlist_size": len(watch), "watchlist_snapshot_offerable": sum(r["offerable"] == "true" for r in watch),
            "later_step_lookups": {gap: {k: step.get(k) for k in ("state", "reason")} for gap, step in overrides.items()},
            "latest_board": latest_meta,
            "coverage": "Complete board response, not complete gaps.json; exact statements absent.",
            "model": "Conditional reward per 1000 ordered-case gate evaluations; not seconds, GB, expected acceptance, or external synthesis cost.",
            "verification": "UNVERIFIED computed aggregates; official JSON was read but rendered page had no gap rows."}
    (args.out / "board-snapshot.json").write_text(json.dumps(meta, indent=2) + "\n")
    print(json.dumps(meta, indent=2))


if __name__ == "__main__":
    main()
