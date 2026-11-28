#!/usr/bin/env python3
"""Recompute memfit TSVs offline from snapshot.json and pinned Lean source files.

Run from any directory: python3 results/memfit/reproduce.py [--check].
The source hashes are mandatory. This performs no network requests or Lean builds.
These are exploratory predictions, not measured memory bounds or checker verdicts.
"""

import argparse
import csv
import hashlib
import io
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
PREFIX = "∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6"
CONSTANT = re.compile(r"Nat\.testBit \((\d+) \* 2 \^ 32 \+ (\d+)\)")
TABLE_DEF = re.compile(r"^def ((?:s\d+|b\d+|gb|inner))(K\d+|N|R|I|H|Pos|Neg|Atlas)\b")
UNKNOWN = "NA"
FEATURE_COLUMNS = [
    "gap_id", "points", "HI", "LO", "truth_table_u64", "popcount",
    "minimal_true", "maximal_false", "dependencies", "monotone",
    "minimal_true_masks", "zero_cofactor_dnf_literals", "min_zero_cofactor_dnf_literals",
]
SLICE_COLUMNS = [f"s{i}_{metric}" for i in range(6) for metric in ("rows", "lines", "bytes")]
CANDIDATE_COLUMNS = FEATURE_COLUMNS + [
    "predicted_fit", "prediction_confidence", "prediction_basis", "held_now",
    "offerable_now", "pr_open", "pr_numbers", "posted_at",
] + SLICE_COLUMNS + ["generated_tables_status", "measured_peak_rss_kib", "memory_status"]
KNOWN_COLUMNS = FEATURE_COLUMNS + [
    "evidence_label", "memory_status", "predicted_by_rule", "layout", "source_file",
    "source_sha256", "pre_sbf_prefix_sha256", "prefix_matches_40411", "file_lines", "file_bytes", "SBf",
] + SLICE_COLUMNS + [
    "slice_rows_total", "slice_lines_total", "slice_bytes_total", "combined_table_name",
    "combined_rows", "combined_lines", "combined_bytes", "measured_peak_rss_kib",
]
TABLE_COLUMNS = [
    "gap_id", "table", "rows", "lines", "bytes", "start_line", "end_line",
    "counts_by_level", "source_file", "source_sha256",
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def numeric_id(value):
    require(re.fullmatch(r"L-meta-\d+", value) is not None, f"Unexpected gap id: {value}")
    return int(value.rsplit("-", 1)[1])


def constants(text, label):
    matches = [(int(hi), int(lo)) for hi, lo in CONSTANT.findall(text)]
    require(bool(matches), f"No truth-table constant in {label}")
    require(len(set(matches)) == 1, f"Inconsistent duplicate constants in {label}")
    hi, lo = matches[0]
    require(0 <= hi < 2**32 and 0 <= lo < 2**32, f"Non-32-bit words in {label}")
    return hi, lo


def is_family(statement):
    return statement.startswith(PREFIX) and "Monoton" in statement


def calculate(gap_id, hi, lo, points=UNKNOWN):
    table = hi * 2**32 + lo
    bit = lambda x: (table >> x) & 1
    monotone = all(not bit(x) or bit(x | (1 << i)) for x in range(64) for i in range(6))
    require(monotone, f"Nonmonotone truth table: {gap_id}")
    minimal = [x for x in range(64) if bit(x) and all(
        not bit(x ^ (1 << i)) for i in range(6) if x & (1 << i))]
    maximal_false = [x for x in range(64) if not bit(x) and all(
        bit(x | (1 << i)) for i in range(6) if not x & (1 << i))]
    dependencies = sum(any(bit(x) != bit(x ^ (1 << i)) for x in range(64)) for i in range(6))
    literals = [sum(x.bit_count() for x in minimal if not x & (1 << i)) for i in range(6)]
    # An independent 32-point cofactor calculation checks the literal-count identity.
    for i in range(6):
        remaining = [j for j in range(6) if j != i]
        values = [bit(sum(((x >> k) & 1) << j for k, j in enumerate(remaining))) for x in range(32)]
        cofactor_minimal = [x for x in range(32) if values[x] and all(
            not values[x ^ (1 << j)] for j in range(5) if x & (1 << j))]
        require(literals[i] == sum(x.bit_count() for x in cofactor_minimal),
                f"Cofactor identity failed: {gap_id}, input {i}")
    return {
        "gap_id": gap_id, "points": points, "HI": hi, "LO": lo, "truth_table_u64": table,
        "popcount": table.bit_count(), "minimal_true": len(minimal),
        "maximal_false": len(maximal_false), "dependencies": dependencies,
        "monotone": "yes", "minimal_true_masks": ",".join(map(str, minimal)),
        "zero_cofactor_dnf_literals": ",".join(map(str, literals)),
        "min_zero_cofactor_dnf_literals": min(literals),
    }


def rule(features):
    return features["min_zero_cofactor_dnf_literals"] <= 10 or features["maximal_false"] <= 7


def prefix_hash(text):
    prefix = text.split("def SBf", 1)[0]
    prefix = re.sub(r"L_meta_\d+", "L_meta_ID", prefix)
    lines = [line.rstrip() for line in prefix.splitlines()
             if line.strip() and not line.lstrip().startswith("--")]
    return hashlib.sha256(("\n".join(lines) + "\n").encode("utf-8")).hexdigest()


def read_source(source):
    relative = Path(source["file"])
    require(not relative.is_absolute() and ".." not in relative.parts, "Unsafe source path")
    require(relative.parent == Path("lean/PEqualNP/Outside"), "Unexpected proof directory")
    path = REPO / relative
    require(path.is_file() and not path.is_symlink(), f"Missing/plain source file required: {relative}")
    data = path.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    require(digest == source["sha256"], f"Pinned source hash mismatch: {relative}")
    text = data.decode("utf-8")
    require(prefix_hash(text) == source["pre_sbf_prefix_sha256"], "Prefix hash mismatch")
    hi, lo = constants(text, str(relative))
    require((hi, lo) == (source["HI"], source["LO"]), f"Source/snapshot constant mismatch: {relative}")
    theorem = re.search(r"^theorem PEqualNP\.Outside\." + re.escape(relative.stem) + r"\s*:\s*(.*)", text, re.M)
    require(theorem is not None and is_family(theorem.group(1)), f"Wrong theorem family: {relative}")
    require(source["in_checked_snapshot"] is True, f"Unconfirmed merged label: {relative}")
    lines = text.splitlines(keepends=True)
    locations = {}
    for index, line in enumerate(lines):
        match = TABLE_DEF.match(line)
        if match:
            name, component = match.groups()
            locations.setdefault(name, []).append((index, component))
    require(bool(locations), f"No certificate tables in {relative}")
    tables = {}
    for name, entries in locations.items():
        first, last = entries[0][0], entries[-1][0]
        require(entries[-1][1] == "Atlas", f"Unexpected last table declaration: {relative}, {name}")
        block = "".join(lines[first:last + 1])
        counts_match = re.search(r"^def " + re.escape(name) + r"N\b[^\n]*\n(.*?)(?=^def )", block, re.M | re.S)
        require(counts_match is not None, f"Missing row counts: {relative}, {name}")
        body = counts_match.group(1)
        require(re.search(r"^\s*\| _ => 0\s*$", body, re.M) is not None,
                f"Nonzero/missing row-count default: {relative}, {name}")
        pairs = [(int(level), int(count)) for level, count in re.findall(r"^\s*\| (\d+) => (\d+)\s*$", body, re.M)]
        require(bool(pairs) and len({level for level, _ in pairs}) == len(pairs),
                f"Invalid row-count cases: {relative}, {name}")
        tables[name] = {
            "gap_id": source["id"], "table": name, "rows": sum(count for _, count in pairs),
            "lines": last - first + 1, "bytes": len(block.encode("utf-8")),
            "start_line": first + 1, "end_line": last + 1,
            "counts_by_level": ";".join(f"{level}:{count}" for level, count in pairs),
            "source_file": source["file"], "source_sha256": digest,
        }
    sbf = re.search(r"^def SBf\b[^\n]*:=\s*\[([^\]]*)\]", text, re.M)
    require(sbf is not None, f"Missing SBf: {relative}")
    sbf_values = [int(value.strip()) for value in sbf.group(1).split(",")]
    return tables, len(lines), len(data), ",".join(map(str, sbf_values))


def tsv(columns, rows):
    stream = io.StringIO(newline="")
    writer = csv.DictWriter(stream, fieldnames=columns, delimiter="\t", lineterminator="\n", extrasaction="raise")
    writer.writeheader()
    writer.writerows(rows)
    return stream.getvalue().encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Verify existing TSVs without writing")
    args = parser.parse_args()
    snapshot = json.loads((HERE / "snapshot.json").read_text())
    require(snapshot["schema_version"] == 1, "Unsupported snapshot schema")
    gaps = snapshot["gaps"]
    sources = snapshot["merged_template_sources"]
    failures = snapshot["reported_nonfits"]
    require(len(gaps) == snapshot["source"]["filtered_gap_count"], "Filtered census count mismatch")
    require(len({g["id"] for g in gaps}) == len(gaps), "Duplicate open gap id")
    require(len({s["id"] for s in sources}) == len(sources), "Duplicate source gap id")
    require(len({s["id"] for s in failures}) == len(failures), "Duplicate failure gap id")
    require(not ({g["id"] for g in gaps} & {s["id"] for s in sources}), "Open/merged overlap")
    reference = next((s for s in sources if s["id"] == "L-meta-40411"), None)
    require(reference is not None, "Missing reference template")
    require(reference["pre_sbf_prefix_sha256"] == snapshot["upstream"]["reference_pre_sbf_prefix_sha256"],
            "Reference prefix mismatch")
    for source in sources:
        require(source["file"] == f"lean/PEqualNP/Outside/{source['id'].replace('-', '_')}.lean",
                "Source id/path mismatch")
        require(source["prefix_matches_40411"] ==
                (source["pre_sbf_prefix_sha256"] == reference["pre_sbf_prefix_sha256"]),
                "Prefix comparison label mismatch")
    failure_ids = {f["id"] for f in failures}
    require(failure_ids <= {g["id"] for g in gaps}, "Missing reported failure")
    candidates = []
    for gap in sorted(gaps, key=lambda g: (-g["weight"], not g["offerable_now"], numeric_id(g["id"]))):
        require(is_family(gap["statement"]), f"Wrong gap family: {gap['id']}")
        hi, lo = constants(gap["statement"], gap["id"])
        features = calculate(gap["id"], hi, lo, gap["weight"])
        predicted = rule(features)
        if gap["id"] in failure_ids:
            require(not predicted, "Rule conflicts with reported failure")
            label, confidence, basis = "no", "user_report_not_reproduced", "reported_combined_check_exceeded_16_GiB"
        elif predicted:
            label, confidence, basis = "yes", "low", "exploratory_L0_le_10_or_maximal_false_le_7"
        else:
            label, confidence, basis = "unsure", "unmeasured", "outside_empirical_positive_rule"
        row = features | {
            "predicted_fit": label, "prediction_confidence": confidence, "prediction_basis": basis,
            "held_now": str(gap["held_now"]).lower(), "offerable_now": str(gap["offerable_now"]).lower(),
            "pr_open": gap["pr_open"], "pr_numbers": ",".join(map(str, gap["pr_numbers"])),
            "posted_at": gap["posted_at"], "generated_tables_status": "UNVERIFIED_generated_file_unavailable",
            "measured_peak_rss_kib": UNKNOWN, "memory_status": "UNVERIFIED_no_local_Lean_measurement",
        } | {column: UNKNOWN for column in SLICE_COLUMNS}
        candidates.append(row)
    known, table_rows = [], []
    for source in sorted(sources, key=lambda s: numeric_id(s["id"])):
        features = calculate(source["id"], source["HI"], source["LO"])
        tables, file_lines, file_bytes, sbf = read_source(source)
        six_slices = all(f"s{i}" in tables for i in range(6)) and "gb" in tables
        if six_slices:
            layout, slice_names, combined = "s0_s5_plus_gb", [f"s{i}" for i in range(6)], "gb"
        else:
            require(source["id"] == "L-meta-43706" and "inner" in tables,
                    f"Unknown custom layout: {source['id']}")
            layout, slice_names, combined = "b0_b9_plus_inner", [f"b{i}" for i in range(10)], "inner"
            require(all(name in tables for name in slice_names), "Incomplete custom slice table set")
        row = features | {
            "evidence_label": "merged_and_checked_snapshot", "memory_status": "UNVERIFIED_no_peak_RSS",
            "predicted_by_rule": "yes" if rule(features) else "unsure", "layout": layout,
            "source_file": source["file"], "source_sha256": source["sha256"],
            "pre_sbf_prefix_sha256": source["pre_sbf_prefix_sha256"],
            "prefix_matches_40411": str(source["prefix_matches_40411"]).lower(),
            "file_lines": file_lines, "file_bytes": file_bytes, "SBf": sbf,
            "slice_rows_total": sum(tables[name]["rows"] for name in slice_names),
            "slice_lines_total": sum(tables[name]["lines"] for name in slice_names),
            "slice_bytes_total": sum(tables[name]["bytes"] for name in slice_names),
            "combined_table_name": combined, "combined_rows": tables[combined]["rows"],
            "combined_lines": tables[combined]["lines"], "combined_bytes": tables[combined]["bytes"],
            "measured_peak_rss_kib": UNKNOWN,
        }
        for i in range(6):
            for metric in ("rows", "lines", "bytes"):
                row[f"s{i}_{metric}"] = tables.get(f"s{i}", {}).get(metric, UNKNOWN)
        known.append(row)
        table_rows.extend(tables.values())
    by_id = {row["gap_id"]: row for row in candidates}
    for failure in failures:
        source = by_id[failure["id"]]
        require((source["HI"], source["LO"]) == (failure["HI"], failure["LO"]), "Failure constant mismatch")
        row = {column: source[column] for column in FEATURE_COLUMNS}
        row |= {column: UNKNOWN for column in KNOWN_COLUMNS if column not in row}
        row |= {"evidence_label": "user_report_combined_check_exceeded_16_GiB", "memory_status": "UNVERIFIED_user_report_only",
                "predicted_by_rule": "unsure", "layout": "UNVERIFIED_generated_file_unavailable"}
        known.append(row)
    known.sort(key=lambda row: numeric_id(row["gap_id"]))
    table_rows.sort(key=lambda row: (numeric_id(row["gap_id"]), row["start_line"]))
    outputs = {"candidates.tsv": tsv(CANDIDATE_COLUMNS, candidates), "known.tsv": tsv(KNOWN_COLUMNS, known),
               "tables.tsv": tsv(TABLE_COLUMNS, table_rows)}
    for name, data in outputs.items():
        path = HERE / name
        if args.check:
            require(path.is_file() and path.read_bytes() == data, f"Stale/missing generated file: {name}")
        else:
            path.write_bytes(data)
    counts = {label: sum(row["predicted_fit"] == label for row in candidates) for label in ("yes", "no", "unsure")}
    print(json.dumps({"mode": "check" if args.check else "write", "candidates": len(candidates),
                      "known": len(known), "certificate_tables": len(table_rows), "predictions": counts,
                      "source_hashes_verified": len(sources)}, sort_keys=True))


if __name__ == "__main__":
    main()
