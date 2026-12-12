#!/usr/bin/env python3
"""Validate and record a fresh r3 driver run with complete public inputs."""

import argparse
import datetime
import json
from pathlib import Path
import re
import subprocess

from reproduction_export import export_reproduction, read_csv

ROOT = Path(__file__).resolve().parent.parent


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--replica", required=True, type=Path)
    parser.add_argument("--log", required=True, type=Path)
    args = parser.parse_args()
    replica = args.replica.resolve()
    data = ROOT / "data"
    export = export_reproduction(
        replica, "reproduction_r3_selfcheck", args.log,
        data / "reproduction_r3_selfcheck.log",
    )
    log_text = args.log.read_text(errors="replace")
    proof = (replica / "data/formal_verification.txt").read_text()
    dependencies = re.findall(r"depends on axioms: \[([^]]*)\]", proof)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    unexpected = sorted({
        item.strip() for group in dependencies for item in group.split(",")
        if item.strip() and item.strip() not in allowed
    })
    theorem_checks = [
        "AutoDrop.thm2" if "AutoDrop.thm2 (P" in proof else None,
        "AutoDrop.execB_preserves" if "AutoDrop.execB_preserves (P" in proof else None,
    ]
    theorem_checks = [name for name in theorem_checks if name]
    passed = (
        "artifact validation passed: corpus, detectors, timings, proofs, tables, and style" in log_text
        and export["timing_rows"] == 96 and export["corpus_cells_verified"] == 50
        and len(theorem_checks) == 2 and "error:" not in proof
        and "placeholder_count=0" in proof and not unexpected
    )
    commit = subprocess.run(
        ["git", "-C", str(replica), "rev-parse", "HEAD"],
        check=True, text=True, stdout=subprocess.PIPE,
    ).stdout.strip()
    record = {
        "schema_version": 1,
        "checked_at": datetime.datetime.now().astimezone().isoformat(),
        "source": {
            "repository": "https://github.com/nizam-mantiq-lang/paper-autodrop",
            "commit": commit,
        },
        "verification_type": "author-run fresh public clone of r3 using previously verified compiler worktrees",
        "third_party_replication": False,
        "passed": passed,
        "checks": {
            "reproduction_driver": "passed" if passed else "failed",
            "corpus_configurations": 10,
            "timing_rows_regenerated": export["timing_rows"],
            "table_regenerated": True,
            "theorem_statements_printed_with_check": theorem_checks,
            "proof_placeholders": 0,
            "unexpected_axioms": unexpected,
            "artifact_validator": "passed" if passed else "failed",
            "public_raw_evidence": export,
        },
        "limitations": [
            "This is not independent third-party or different-hardware replication.",
            "This second run reused compiler worktrees that had already completed the independent clean-clone bootstrap; it did not rebuild those compilers.",
            "Exact wall-clock equality is not expected.",
        ],
        "evidence": {
            "full_log": "data/reproduction_r3_selfcheck.log",
            "fresh_corpus_csv_directory": "data/reproduction_r3_selfcheck",
            "fresh_raw_corpus_directory": "data/reproduction_r3_selfcheck/raw/corpus",
            "fresh_raw_detector_directory": "data/reproduction_r3_selfcheck/raw/detectors",
            "fresh_timing_rows": "data/reproduction_r3_selfcheck/portstress_runs.csv",
            "fresh_formal_audit": "data/reproduction_r3_selfcheck/formal_verification.txt",
        },
    }
    (data / "reproduction_r3_selfcheck.json").write_text(
        json.dumps(record, indent=2, sort_keys=True) + "\n"
    )
    print(json.dumps({"passed": passed, "public_raw_evidence": export}, indent=2))
    if not passed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
