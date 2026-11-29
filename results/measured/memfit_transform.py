#!/usr/bin/env python3
"""Split kernel-evaluated certificate blocks without changing their statements.

Input is a fully generated L_meta_40411-family proof. This tool does not generate
search certificates: those must already be valid for the posted truth table.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path
import re


LIMITS = "set_option maxRecDepth 32768 in\nset_option maxHeartbeats 0 in\n"
BLOCK = re.compile(
    r"(?P<options>(?:^set_option (?:maxRecDepth|maxHeartbeats|synthInstance\.maxSize|"
    r"synthInstance\.maxHeartbeats) \d+ in\n)*)"
    r"^(?P<kind>theorem|lemma) (?P<name>\w+) : Interval (?P<atlas>\w+) "
    r"(?P<level>\d+) (?P<start>\d+) (?P<count>\d+) := "
    r"block_range \(n:=(?P<n>\d+)\) \(by decide \+kernel\)$",
    re.MULTILINE,
)
POSTED = re.compile(r"^theorem PEqualNP\.Outside\.L_[a-z0-9_]+\s*:", re.MULTILINE)


def final_theorem(source: str) -> str:
    matches = list(POSTED.finditer(source))
    if len(matches) != 1:
        raise ValueError(f"expected exactly one fully qualified posted theorem, found {len(matches)}")
    # The transformation is deliberately stricter than type equivalence: the
    # whole final declaration, including its proof, must remain byte-identical.
    return source[matches[0].start():]


def balanced_concat(names: list[str]) -> str:
    if len(names) == 1:
        return names[0]
    middle = len(names) // 2
    return f"(concat {balanced_concat(names[:middle])} {balanced_concat(names[middle:])})"


def chunk_blocks(source: str, size: int) -> tuple[str, dict]:
    if size < 1:
        raise ValueError("chunk size must be positive")
    stats = collections.Counter()
    identifiers = set(re.findall(r"\b\w+\b", source))

    def split(match: re.Match) -> str:
        name, atlas = match["name"], match["atlas"]
        level, start, count = (int(match[key]) for key in ("level", "start", "count"))
        if count != int(match["n"]):
            raise ValueError(f"inconsistent block length for {name}")
        stats["input_blocks"] += 1
        stats["rows"] += count
        if count <= size:
            stats["output_blocks"] += 1
            return match[0]
        stats["split_blocks"] += 1
        pieces, names = [], []
        for offset in range(0, count, size):
            n = min(size, count - offset)
            helper = f"{name}_memfit_{offset}"
            if helper in identifiers:
                raise ValueError(f"helper name collision: {helper}")
            names.append(helper)
            pieces.append(
                f"{match['options'] or LIMITS}lemma {helper} : "
                f"Interval {atlas} {level} {start + offset} {n} := "
                f"block_range (n:={n}) (by decide +kernel)\n"
            )
        stats["output_blocks"] += len(names)
        pieces.append(
            f"{match['kind']} {name} : Interval {atlas} {level} {start} {count} := "
            f"{balanced_concat(names)}"
        )
        return "".join(pieces)

    result = BLOCK.sub(split, source)
    if not stats["input_blocks"]:
        raise ValueError("no recognized certificate blocks; refusing an unchanged output")
    return result, dict(stats)


def split_full_bound(source: str) -> tuple[str, int]:
    """Move six independent closed slice computations out of fullBound."""
    if re.search(r"\bmemfit_slice_[0-5]\b", source):
        raise ValueError("helper name collision: memfit_slice_0 through memfit_slice_5 are reserved")
    header = re.search(r"^(?:theorem|lemma) fullBound\b.* := by\n", source, re.MULTILINE)
    if not header:
        raise ValueError("fullBound declaration not found")
    next_decl = re.search(r"^(?:def|theorem|lemma) ", source[header.end():], re.MULTILINE)
    if not next_decl:
        raise ValueError("cannot find end of fullBound")
    stop = header.end() + next_decl.start()
    body = source[header.end():stop]
    slices = re.compile(
        r"^  have s(?P<i>[0-5]) : (?P<type>Slice[^\n]+) :=\n"
        r"    (?P<proof>slice_correct[^\n]+)\n", re.MULTILINE
    )
    helpers = []

    def lift(match: re.Match) -> str:
        i = match["i"]
        proof = re.sub(rf"\bcerts{i}\b", "cert", match["proof"])
        helpers.append(
            f"{LIMITS}lemma memfit_slice_{i} (cert : Complete s{i}Atlas) : "
            f"{match['type']} :=\n  {proof}\n"
        )
        return f"  have s{i} : {match['type']} := memfit_slice_{i} certs{i}\n"

    body, count = slices.subn(lift, body)
    if count != 6:
        raise ValueError(f"expected six fullBound slices, found {count}")
    return (source[:header.start()] + "\n".join(helpers) + "\n" +
            source[header.start():header.end()] + body + source[stop:]), count


def six_input_width(source: str) -> tuple[str, dict]:
    """Specialize the generic nine-input core to six inputs and 64 rows.

    The concrete certificate still has to pass Lean. Reject words that depend
    on the three removed coordinates instead of silently dropping that data.
    """
    before, marker, after = source.partition("def SBf")
    if not marker or "abbrev Sig := BitVec 512" not in before:
        raise ValueError("expected the 512-row template core before SBf")
    if "Fin 6 → Bool" not in after:
        raise ValueError("expected a six-input posted statement")
    mask = (1 << 64) - 1
    repetitions = sum(1 << (64 * i) for i in range(8))
    words = 0

    def compact_word(word: str) -> str:
        nonlocal words
        value = int(word, 16)
        if value != (value & mask) * repetitions:
            raise ValueError("signature does not repeat the low 64 bits eight times")
        words += 1
        return hex(value & mask)

    inputs = re.search(r"^def inputs : List Sig := \[(.*?)\]$", before, re.MULTILINE)
    if not inputs:
        raise ValueError("input signature list not recognized")
    old_inputs = inputs[1].split(",")
    if len(old_inputs) != 9:
        raise ValueError("expected nine input signatures")
    new_inputs = ",".join(compact_word(word.strip()) for word in old_inputs[:6])
    before = before[:inputs.start(1)] + new_inputs + before[inputs.end(1):]
    before = re.sub(r"\b512\b", "64", before)
    before = re.sub(r"\b9\b", "6", before)
    # The packed locate tables were generated using the hash of a repeated
    # 512-bit word. Preserve that hash after narrowing the semantic signature.
    # The repetition factor is 1 + 2^64 + ... + 2^448; modulo 2^61-1 this is
    # 1 + 8 + ... + 8^7 = 2396745.
    hash_modulus = 2305843009213693951
    hash_multiplier = repetitions % hash_modulus
    assert hash_multiplier == sum(8**i for i in range(8)) == 2396745
    old_hash = "def keyWord (v : Sig) :=\n  let n := v.toNat % 2305843009213693951\n"
    new_hash = ("def keyWord (v : Sig) :=\n  let n := "
                f"(v.toNat * {hash_multiplier}) % {hash_modulus}\n")
    if before.count(old_hash) != 1:
        raise ValueError("expected template signature hash; cannot safely reuse packed locate tables")
    before = before.replace(old_hash, new_hash, 1)
    before, removed = re.subn(
        r"^(?:theorem|lemma) coordinate[678] : [^\n]*\n", "", before, flags=re.MULTILINE
    )
    if removed != 3:
        raise ValueError(f"expected three unused coordinate lemmas, found {removed}")
    before, removed_cases = re.subn(r"^  · exact coordinate[678] r\n", "", before, flags=re.MULTILINE)
    if removed_cases != 3:
        raise ValueError("input_coords cases not recognized")

    atlas = re.compile(
        r"^(def \w+Atlas : Atlas := ⟨\d+,rawDecor (\d+) \w+ \w+,\s*)(0x[0-9a-fA-F]+)",
        re.MULTILINE,
    )

    def compact_atlas(match: re.Match) -> str:
        if int(match[2]) > 63:
            raise ValueError("certificate selects an input outside the first six")
        return match[1] + compact_word(match[3])

    after, atlas_count = atlas.subn(compact_atlas, after)
    if atlas_count != 7:
        raise ValueError(f"expected six slice atlases plus main atlas, found {atlas_count}")
    after, full_count = re.subn(
        r"^(def fullWord : Sig := )(0x[0-9a-fA-F]+)$",
        lambda match: match[1] + compact_word(match[2]), after, flags=re.MULTILINE,
    )
    if full_count != 1:
        raise ValueError("fullWord signature not recognized")
    return before + marker + after, {"signature_bits": 64, "input_columns": 6,
                                    "compacted_signature_literals": words,
                                    "hash_modulus": hash_modulus,
                                    "hash_periodic_multiplier": hash_multiplier}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--chunk-size", type=int)
    parser.add_argument("--split-full-bound", action="store_true")
    parser.add_argument("--six-input-width", action="store_true",
                        help="Specialize 512-row core to 64 rows; require periodic signatures")
    parser.add_argument("--minimal-imports", action="store_true",
                        help="Replace Mathlib umbrella with the used BitVec/tactic modules")
    parser.add_argument("--ordinary-decide", action="store_true",
                        help="Experimental: use the elaborator for kernel-decide blocks")
    parser.add_argument("--metadata", type=Path)
    parser.add_argument("--allow-oversize", action="store_true",
                        help="Diagnostic override: permit outputs above the proof guard's 512 KiB limit")
    args = parser.parse_args()
    if not (args.chunk_size or args.split_full_bound or args.ordinary_decide or
            args.six_input_width or args.minimal_imports):
        parser.error("select at least one transformation")
    original = args.input.read_text(encoding="utf-8")
    posted = final_theorem(original)
    source = original
    report = {"input": str(args.input), "output": str(args.output),
              "input_sha256": hashlib.sha256(original.encode()).hexdigest()}
    if args.minimal_imports:
        if not source.startswith("import Mathlib\nimport PEqualNP.Defs\n"):
            raise ValueError("expected the template's two leading import lines")
        source = source.replace(
            "import Mathlib\n",
            "import Mathlib.Data.BitVec\nimport Mathlib.Tactic.FinCases\n"
            "import Mathlib.Tactic.Tauto\nimport Mathlib.Tactic.Push\n", 1,
        )
        report["minimal_imports"] = True
    if args.six_input_width:
        source, stats = six_input_width(source)
        report["six_input_width"] = stats
    if args.chunk_size:
        source, stats = chunk_blocks(source, args.chunk_size)
        report.update({"chunk_size": args.chunk_size, "chunk_statistics": stats})
    if args.split_full_bound:
        source, count = split_full_bound(source)
        report["independent_slices"] = count
    if args.ordinary_decide:
        count = source.count("decide +kernel")
        source = source.replace("decide +kernel", "decide")
        report["ordinary_decide_replacements"] = count
    if final_theorem(source) != posted:
        raise ValueError("transformation changed the final posted theorem declaration")
    report["posted_theorem_unchanged"] = True
    report["posted_theorem_sha256"] = hashlib.sha256(posted.encode()).hexdigest()
    report["output_sha256"] = hashlib.sha256(source.encode()).hexdigest()
    report["input_bytes"] = len(original.encode())
    report["output_bytes"] = len(source.encode())
    report["within_512_kib"] = report["output_bytes"] <= 512 * 1024
    if not report["within_512_kib"] and not args.allow_oversize:
        parser.error(f"output would have {report['output_bytes']} bytes, above 512 KiB; "
                     "use --allow-oversize only for a diagnostic experiment")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(source, encoding="utf-8")
    formatted = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.metadata:
        args.metadata.write_text(formatted, encoding="utf-8")
    print(formatted, end="")


if __name__ == "__main__":
    main()
