#!/usr/bin/env bash
# Reproduce all paper artifacts from three previously prepared worktrees.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
CLEAN_DIR="${CLEAN_DIR:-/tmp/opencode/autodrop-91a43d2}"
M01_DIR="${M01_DIR:-/tmp/opencode/autodrop-m01}"
FIXED_DIR="${FIXED_DIR:-/tmp/opencode/autodrop-07ef273}"
CLEAN_BIN="${CLEAN_BIN:-$CLEAN_DIR/bootstrap/nizam-linux-x86_64}"
M01_BIN="${M01_BIN:-$M01_DIR/nizam-m01}"
FIXED_BIN="${FIXED_BIN:-$FIXED_DIR/nizam-pin}"
RUN_OFFICIAL_SUITE="${RUN_OFFICIAL_SUITE:-0}"

for mode in base asan rf_base rf_asan; do
    NIZAM_BIN="$CLEAN_BIN" MANTIQ="$CLEAN_DIR" VARIANT=clean \
        bash "$ROOT/code/corpus/run_corpus.sh" "$mode"
done
for mode in mut_base mut_asan rf_mut_base rf_mut_asan; do
    NIZAM_BIN="$M01_BIN" MANTIQ="$M01_DIR" VARIANT=M01 \
        bash "$ROOT/code/corpus/run_corpus.sh" "$mode"
done
for mode in rf_fixed_base rf_fixed_asan; do
    NIZAM_BIN="$FIXED_BIN" MANTIQ="$FIXED_DIR" VARIANT=p4-p5-fixes \
        bash "$ROOT/code/corpus/run_corpus.sh" "$mode"
done

python3 "$ROOT/code/mutation/run_detectors.py" \
    --compiler "$M01_BIN" --source "$M01_DIR" --variant M01 \
    --group targeted --output "$ROOT/data/mutation_m01_targeted.csv"
python3 "$ROOT/code/mutation/run_detectors.py" \
    --compiler "$M01_BIN" --source "$M01_DIR" --variant M01 \
    --group self --output "$ROOT/data/mutation_m01_self.csv"
if [ "$RUN_OFFICIAL_SUITE" = 1 ]; then
    python3 "$ROOT/code/mutation/run_detectors.py" \
        --compiler "$FIXED_BIN" --source "$FIXED_DIR" --variant p4-p5-fixes \
        --group suite --output "$ROOT/data/repair_07ef273_suite.csv"
fi

NIZAM_BIN="$FIXED_BIN" MANTIQ="$FIXED_DIR" VARIANT=p4-p5-fixes \
    RUNS="${RUNS:-21}" WARMUPS="${WARMUPS:-3}" \
    bash "$ROOT/code/portstress/run_portstress.sh"
bash "$ROOT/code/formal/check.sh"
python3 "$ROOT/code/generate_results.py"
python3 "$ROOT/code/check_references.py"
python3 "$ROOT/code/validate_artifacts.py"
typst compile "$ROOT/writing/main.typ"
python3 "$ROOT/code/generate_manifest.py"
