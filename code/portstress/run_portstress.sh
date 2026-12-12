#!/usr/bin/env bash
# Build four portstress configurations, then measure interleaved trials.
# Defaults: 3 warmups and 21 measured trials per configuration.
# Output: data/portstress.csv, data/portstress_runs.csv, durable build logs,
#         and data/environment_portstress.json.

set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$HERE/../.." && pwd)"
OUT="$REPO_ROOT/data/portstress.csv"
RAW_CSV="$REPO_ROOT/data/portstress_runs.csv"
RAW="$REPO_ROOT/data/raw/portstress"
mkdir -p "$REPO_ROOT/data" "$RAW"

NIZAM_BIN="${NIZAM_BIN:-$HOME/.local/share/nizam-tools/nizam-new}"
MANTIQ="${MANTIQ:-$REPO_ROOT/../mantiq}"
VARIANT="${VARIANT:-clean}"
RUNS="${RUNS:-21}"
WARMUPS="${WARMUPS:-3}"
export ZIG14="${ZIG14:-/home/red-x/zig14/zig-x86_64-linux-0.14.1/zig}"
export PATH="$(dirname "$ZIG14"):$PATH"
export NIZAM_STD_PATH="${NIZAM_STD_PATH:-$MANTIQ}"
export CPATH="${MANTIQ}/vendor:${MANTIQ}:${CPATH:-}"
export LD_LIBRARY_PATH="${MANTIQ}:${LD_LIBRARY_PATH:-}"

VER="$("$NIZAM_BIN" version 2>/dev/null | head -1)"
COMMIT="$(git -C "$MANTIQ" rev-parse --short=7 HEAD 2>/dev/null || echo unknown)"
COMPILER_SHA="$(sha256sum "$NIZAM_BIN" | awk '{print $1}')"
python3 "$REPO_ROOT/code/record_environment.py" \
    --output "$REPO_ROOT/data/environment_portstress.json" \
    --experiment portstress --compiler "$NIZAM_BIN" --source "$MANTIQ" \
    --variant "$VARIANT"
printf '{"runs_per_config":%s,"warmups_per_config":%s,"schedule":"rotating interleaved configurations","clock":"time.perf_counter_ns","timing_scope":"process startup, workload, and final stdout write"}\n' \
    "$RUNS" "$WARMUPS" > "$REPO_ROOT/data/portstress_protocol.json"

cat "$HERE/rf_override.nz" "$HERE/portstress.nz" > "$RAW/portstress_rf.nz"
cat "$HERE/rf_override.nz" "$HERE/portstress_deep.nz" > "$RAW/portstress_rf_deep.nz"

build_one() {
    local name="$1" src="$2"
    local bin="/tmp/opencode/portstress_${name}"
    rm -f "$bin"
    "$NIZAM_BIN" build "$src" -o "$bin" --no-cache --lib-dir "$MANTIQ" \
        > "$RAW/${name}.build.txt" 2>&1
}

build_one leak "$HERE/portstress.nz"
build_one rf "$RAW/portstress_rf.nz"
build_one leak_deep "$HERE/portstress_deep.nz"
build_one rf_deep "$RAW/portstress_rf_deep.nz"

python3 "$HERE/measure.py" \
    --runs "$RUNS" --warmups "$WARMUPS" \
    --raw "$RAW_CSV" --summary "$OUT" \
    --ver "$VER" --commit "$COMMIT" --compiler-sha "$COMPILER_SHA" \
    "leak=/tmp/opencode/portstress_leak" \
    "rf=/tmp/opencode/portstress_rf" \
    "leak_deep=/tmp/opencode/portstress_leak_deep" \
    "rf_deep=/tmp/opencode/portstress_rf_deep"

cat "$OUT"
