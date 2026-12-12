#!/usr/bin/env python3
"""Fail if recorded artifacts no longer support the manuscript's core claims."""

import csv
import json
from pathlib import Path
import re
import statistics

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
PROBES = {
    "p1_byval_read_init", "p2_struct_reassign", "p3_capture_list",
    "p4_interned_literal", "p5_alias_return",
}
MODES = [
    "base", "asan", "mut_base", "mut_asan", "rf_base", "rf_asan",
    "rf_mut_base", "rf_mut_asan", "rf_fixed_base", "rf_fixed_asan",
]
failures = []


def require(condition, message):
    if not condition:
        failures.append(message)


def rows(name):
    with (DATA / name).open() as stream:
        return list(csv.DictReader(line for line in stream if not line.startswith("#")))


def probe_rows(mode):
    result = {row["probe"]: row for row in rows(f"corpus_{mode}.csv")}
    require(set(result) == PROBES, f"corpus_{mode}.csv has wrong probe set")
    for probe, row in result.items():
        require(len(row["compiler_sha256"]) == 64, f"{mode}/{probe}: invalid compiler hash")
        require((ROOT / row["raw_output"]).is_file(), f"{mode}/{probe}: missing raw output")
    return result


def main():
    corpus = {mode: probe_rows(mode) for mode in MODES}
    require(corpus["rf_base"]["p1_byval_read_init"]["exit"] == "0", "clean p1 plain is not clean")
    require(corpus["rf_asan"]["p1_byval_read_init"]["exit"] == "0", "clean p1 ASan is not clean")
    require(corpus["rf_mut_base"]["p1_byval_read_init"]["exit"] == "134", "M01 p1 plain is not SIGABRT")
    p1_report = (ROOT / corpus["rf_mut_asan"]["p1_byval_read_init"]["raw_output"]).read_text()
    require("AddressSanitizer: attempting double-free" in p1_report, "M01 p1 lacks ASan double free")
    for probe in ("p4_interned_literal", "p5_alias_return"):
        require(corpus["rf_base"][probe]["exit"] == "134", f"{probe} residual plain failure missing")
        require(corpus["rf_mut_base"][probe]["exit"] == "134", f"{probe} M01 baseline changed unexpectedly")
        require(corpus["rf_fixed_base"][probe]["exit"] == "0", f"{probe} fixed plain is not clean")
        require(corpus["rf_fixed_asan"][probe]["exit"] == "0", f"{probe} fixed ASan is not clean")
    for probe in ("p2_struct_reassign", "p3_capture_list"):
        report = (ROOT / corpus["rf_fixed_asan"][probe]["raw_output"]).read_text()
        require("LeakSanitizer: detected memory leaks" in report, f"{probe} fixed LSan report missing")

    for name, expected in (("mutation_m01_targeted.csv", 4), ("mutation_m01_self.csv", 2)):
        detectors = rows(name)
        require(len(detectors) == expected, f"{name}: expected {expected} checks")
        require(all(row["mutant_detected"] == "false" for row in detectors), f"{name}: unexpected M01 detection")
        for row in detectors:
            require((ROOT / row["raw_build"]).is_file(), f"{name}: missing build log")
            if row["raw_run"]:
                require((ROOT / row["raw_run"]).is_file(), f"{name}: missing run log")

    summary = rows("portstress.csv")
    require(len(summary) == 4, "portstress.csv must contain four configurations")
    raw = rows("portstress_runs.csv")
    require(len(raw) == 96, f"expected 96 portstress rows, found {len(raw)}")
    require(len({row["stdout_sha256"] for row in raw}) == 1, "portstress output differs across trials")
    for row in summary:
        measured = [int(item["time_ns"]) for item in raw
                    if item["config"] == row["config"] and item["phase"] == "measured"]
        warmup = [item for item in raw if item["config"] == row["config"] and item["phase"] == "warmup"]
        require(len(measured) == int(row["runs"]) == 21, f"{row['config']}: wrong measured count")
        require(len(warmup) == int(row["warmups"]) == 3, f"{row['config']}: wrong warmup count")
        require(int(row["time_median_ns"]) == int(statistics.median(measured)), f"{row['config']}: median mismatch")
        require(abs(float(row["time_mean_ns"]) - statistics.mean(measured)) < 0.001,
                f"{row['config']}: mean mismatch")
        require(abs(float(row["time_stdev_ns"]) - statistics.stdev(measured)) < 0.001,
                f"{row['config']}: standard deviation mismatch")
        require(int(row["time_min_ns"]) == min(measured), f"{row['config']}: minimum mismatch")
        require(int(row["time_max_ns"]) == max(measured), f"{row['config']}: maximum mismatch")

    proof = (DATA / "formal_verification.txt").read_text()
    require("placeholder_count=0" in proof, "proof placeholder check missing")
    require("error:" not in proof, "Lean verification contains an error")
    dependencies = re.findall(r"depends on axioms: \[([^]]*)\]", proof)
    require(len(dependencies) >= 20, "axiom audit is incomplete")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for group in dependencies:
        used = {item.strip() for item in group.split(",") if item.strip()}
        require(used <= allowed, f"unexpected Lean axioms: {sorted(used - allowed)}")
    require("AutoDrop.thm2 (P" in proof, "Theorem 2 statement is missing from the #check audit")
    require("AutoDrop.execB_preserves (P" in proof, "Theorem 3 statement is missing from the #check audit")

    reproduction_path = DATA / "reproduction_r2.json"
    if reproduction_path.exists():
        reproduction = json.loads(reproduction_path.read_text())
        require(reproduction["passed"] is True, "clean-clone reproduction did not pass")
        require(reproduction["third_party_replication"] is False,
                "clean-clone verification must not be labeled third-party replication")
        checks = reproduction["checks"]
        require(checks["corpus"]["classification_matches"] == 50,
                "clean-clone corpus classifications differ")
        require(checks["detectors"]["checks"] == 6 and checks["detectors"]["passed"],
                "clean-clone detector outcomes differ")
        require(checks["statistics"]["raw_rows"] == 96
                and checks["statistics"]["table_regenerated_from_raw_trials"],
                "clean-clone Table 5 was not regenerated from 96 trials")
        require(checks["formal"]["theorem_source_matches_published"]
                and checks["formal"]["passed"], "clean-clone Lean verification differs")
        public_evidence = checks["public_raw_evidence"]
        require(public_evidence["corpus_cells_verified"] == 50,
                "fresh exported corpus paths were not revalidated")
        require(public_evidence["timing_rows"] == 96,
                "fresh exported timing rows are incomplete")
        require(public_evidence["raw_files"] >= 100,
                "fresh exported raw evidence is incomplete")
        for evidence in reproduction["evidence"].values():
            require((ROOT / evidence).exists(), f"missing reproduction evidence: {evidence}")
        fresh_log = (ROOT / reproduction["evidence"]["full_log"]).read_text(errors="replace")
        require("data/raw/corpus" not in fresh_log and "data/raw/detectors" not in fresh_log,
                "clean-clone log still points to the original raw evidence")

    selfcheck_path = DATA / "reproduction_r3_selfcheck.json"
    if selfcheck_path.exists():
        selfcheck = json.loads(selfcheck_path.read_text())
        require(selfcheck["passed"] is True, "r3 driver verification did not pass")
        require(selfcheck["third_party_replication"] is False,
                "r3 driver verification must not be labeled third-party replication")
        require(selfcheck["checks"]["timing_rows_regenerated"] == 96,
                "r3 driver did not regenerate 96 timing rows")
        require("AutoDrop.thm2" in selfcheck["checks"]["theorem_statements_printed_with_check"],
                "r3 driver did not print Theorem 2 with #check")
        require("AutoDrop.execB_preserves" in selfcheck["checks"]["theorem_statements_printed_with_check"],
                "r3 driver did not print Theorem 3 with #check")
        require((ROOT / selfcheck["evidence"]["full_log"]).is_file(),
                "r3 driver verification log is missing")
        selfcheck_evidence = selfcheck["checks"]["public_raw_evidence"]
        require(selfcheck_evidence["corpus_cells_verified"] == 50,
                "r3 exported corpus paths were not revalidated")
        require(selfcheck_evidence["timing_rows"] == 96
                and selfcheck_evidence["raw_files"] >= 100,
                "r3 exported raw evidence is incomplete")
        for key in ("fresh_corpus_csv_directory", "fresh_raw_corpus_directory",
                    "fresh_raw_detector_directory", "fresh_timing_rows",
                    "fresh_formal_audit"):
            require((ROOT / selfcheck["evidence"][key]).exists(),
                    f"r3 exported evidence is missing: {key}")
        selfcheck_log = (ROOT / selfcheck["evidence"]["full_log"]).read_text(errors="replace")
        require("data/raw/corpus" not in selfcheck_log
                and "data/raw/detectors" not in selfcheck_log,
                "r3 driver log still points to the original raw evidence")

    for path in (ROOT / "writing").rglob("*"):
        if path.suffix in (".typ", ".yml") and path.is_file():
            text = path.read_text()
            require("—" not in text, f"forbidden em dash in {path.relative_to(ROOT)}")
    headings = []
    for path in (ROOT / "writing" / "sections").glob("*.typ"):
        headings.extend(re.findall(r"#heading\(level: 2\)\[(RQ[1-4]):", path.read_text()))
    for rq in ("RQ1", "RQ2", "RQ3", "RQ4"):
        require(headings.count(rq) == 1, f"{rq} occurs {headings.count(rq)} times, expected once")

    result = json.loads((DATA / "result_summary.json").read_text())
    require(set(result["corpus"]) == PROBES, "result_summary.json has wrong probes")
    require(set(result["portstress"]) == {"leak", "rf", "leak_deep", "rf_deep"},
            "result_summary.json has wrong benchmark configurations")

    if failures:
        for failure in failures:
            print(f"FAIL: {failure}")
        raise SystemExit(1)
    print("artifact validation passed: corpus, detectors, timings, proofs, tables, and style")


if __name__ == "__main__":
    main()
