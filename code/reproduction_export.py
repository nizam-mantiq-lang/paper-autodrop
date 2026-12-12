#!/usr/bin/env python3
"""Export fresh-clone evidence with self-contained public artifact paths."""

import argparse
import csv
import hashlib
import json
from pathlib import Path
import shutil

import generate_results

ROOT = Path(__file__).resolve().parent.parent
MODES = [
    "base", "asan", "mut_base", "mut_asan", "rf_base", "rf_asan",
    "rf_mut_base", "rf_mut_asan", "rf_fixed_base", "rf_fixed_asan",
]


def read_csv(path):
    with path.open() as stream:
        return list(csv.DictReader(line for line in stream if not line.startswith("#")))


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rewrite_log(text, name):
    replacements = [
        ("data/raw/", f"data/{name}/raw/"),
        ("data/environment_", f"data/{name}/environment_"),
        ("data/corpus_", f"data/{name}/corpus_"),
        ("data/mutation_m01_", f"data/{name}/mutation_m01_"),
        ("data/portstress_runs.csv", f"data/{name}/portstress_runs.csv"),
        ("data/portstress_protocol.json", f"data/{name}/portstress_protocol.json"),
        ("data/portstress.csv", f"data/{name}/portstress.csv"),
        ("data/result_summary.json", f"data/{name}/result_summary.json"),
        ("data/formal_verification.txt", f"data/{name}/formal_verification.txt"),
    ]
    for old, new in replacements:
        text = text.replace(old, new)
    return text


def export_reproduction(replica, name, log_source=None, log_destination=None):
    replica = Path(replica).resolve()
    destination = ROOT / "data" / name
    raw_source = replica / "data" / "raw"
    if not raw_source.is_dir():
        raise RuntimeError(f"missing fresh raw evidence: {raw_source}")
    destination.mkdir(parents=True, exist_ok=True)
    shutil.copytree(raw_source, destination / "raw", dirs_exist_ok=True)

    patterns = [
        "corpus_*.csv", "mutation_m01_*.csv", "mutation_m01_*.json",
        "environment_*.json", "portstress.csv", "portstress_runs.csv",
        "portstress_protocol.json", "result_summary.json",
        "formal_verification.txt", "pinned_compilers.csv",
    ]
    exported = []
    for pattern in patterns:
        for source in sorted((replica / "data").glob(pattern)):
            target = destination / source.name
            if source.suffix in (".csv", ".json"):
                text = source.read_text()
                text = text.replace("data/raw/", f"data/{name}/raw/")
                text = text.replace(
                    f'data/{source.name}', f'data/{name}/{source.name}'
                )
                target.write_text(text)
            else:
                shutil.copyfile(source, target)
            exported.append(target)

    if log_source is not None and log_destination is not None:
        text = Path(log_source).read_text(errors="replace")
        Path(log_destination).write_text(rewrite_log(text, name))

    # Re-read every exported corpus row to prove that its rewritten raw path
    # exists and classifies exactly as it did in the fresh clone.
    verified_cells = 0
    for mode in MODES:
        filename = f"corpus_{mode}.csv"
        original_rows = {
            row["probe"]: row for row in read_csv(replica / "data" / filename)
        }
        exported_rows = {
            row["probe"]: row for row in read_csv(destination / filename)
        }
        for probe, original in original_rows.items():
            expected = generate_results.classification(original, replica)
            exported = exported_rows[probe]
            raw_path = ROOT / exported["raw_output"]
            if not raw_path.is_file():
                raise RuntimeError(f"exported raw report missing: {raw_path}")
            actual = generate_results.classification(exported, ROOT)
            if actual["kind"] != expected["kind"]:
                raise RuntimeError(
                    f"export changed classification for {mode}/{probe}: "
                    f"{expected['kind']} -> {actual['kind']}"
                )
            if actual["leaked_bytes"] != expected["leaked_bytes"]:
                raise RuntimeError(f"export changed leak total for {mode}/{probe}")
            verified_cells += 1

    for filename in ("mutation_m01_targeted.csv", "mutation_m01_self.csv"):
        for row in read_csv(destination / filename):
            for field in ("raw_build", "raw_run"):
                if row[field] and not (ROOT / row[field]).is_file():
                    raise RuntimeError(f"exported detector log missing: {row[field]}")

    original_runs = replica / "data" / "portstress_runs.csv"
    exported_runs = destination / "portstress_runs.csv"
    if sha256(original_runs) != sha256(exported_runs):
        raise RuntimeError("exported timing rows differ from fresh-clone input")
    raw_rows = len(read_csv(exported_runs))
    raw_files = sum(1 for path in (destination / "raw").rglob("*") if path.is_file())
    result = {
        "destination": f"data/{name}",
        "corpus_cells_verified": verified_cells,
        "timing_rows": raw_rows,
        "raw_files": raw_files,
        "rewritten_log": str(log_destination.relative_to(ROOT)) if log_destination else None,
    }
    if verified_cells != 50 or raw_rows != 96:
        raise RuntimeError(f"incomplete export: {result}")
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--replica", required=True, type=Path)
    parser.add_argument("--name", required=True)
    parser.add_argument("--log", type=Path)
    parser.add_argument("--log-output", type=Path)
    args = parser.parse_args()
    result = export_reproduction(args.replica, args.name, args.log, args.log_output)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
