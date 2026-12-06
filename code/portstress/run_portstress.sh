#!/usr/bin/env bash
# Portstress cost runner (eval §"Remaining cost columns" / Table 2).
#
# Builds the workload in four configurations and measures runtime
# (best of 7 wall-clock runs) and code size (binary bytes + .text
# bytes) into data/portstress.csv.
#
# Configurations:
#   leak      — std's neutered mantiq_free (the shipped allocator regime)
#   rf        — TU-level real-free override (the regime the family
#               crashed under; fixes active)
#   leak_deep — + per-read explicit clone (repair (b), source-level)
#   rf_deep   — real-free + per-read clone
#
# Repairs (a) and (c) are not measurable at this pin: (a) was
# implemented broadly and rejected by the suite (26/53 compile
# failures — a language revision, not a fix); (c) needs fat slots
# (a runtime ABI change). Their columns stay open in Table 2.
#
# Conventions: every output records the compiler's `nizam version`,
# the mantiq commit, and the toolchain binary. No hand-copied numbers.

set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$HERE/../.." && pwd)"
OUT="$REPO_ROOT/data/portstress.csv"
mkdir -p "$REPO_ROOT/data"

NIZAM_BIN="${NIZAM_BIN:-$HOME/.local/share/nizam-tools/nizam-new}"
MANTIQ="${MANTIQ:-$REPO_ROOT/../mantiq}"
export NIZAM_STD_PATH="${NIZAM_STD_PATH:-$MANTIQ}"
export CPATH="${MANTIQ}/vendor:${MANTIQ}:${CPATH:-}"

RUNS="${RUNS:-7}"

echo "config,binary_bytes,text_bytes,time_best_ns,runs,ver,commit" > "$OUT"
VER="$("$NIZAM_BIN" version 2>/dev/null | head -1)"
COMMIT="$(git -C "$MANTIQ" rev-parse --short=7 HEAD 2>/dev/null || echo unknown)"
echo "# ver=$VER commit=$COMMIT bin=$NIZAM_BIN runs=$RUNS $(date -Iseconds)" >> "$OUT"

# .text size via binutils size (decimal bytes), 0 if unavailable.
text_size() {
    size -A "$1" 2>/dev/null | awk '$1 == ".text" { print $2; exit }'
}

build_run() {
    local name="$1" src="$2"
    local bin="/tmp/opencode/portstress_${name}"
    rm -f "$bin"
    if ! "$NIZAM_BIN" build "$src" -o "$bin" --no-cache --lib-dir "$MANTIQ" \
        > "/tmp/opencode/portstress_${name}.build.log" 2>&1; then
        echo "$name,BUILD-FAIL,BUILD-FAIL,0,$RUNS,$VER,$COMMIT" >> "$OUT"
        return 1
    fi
    local bbytes tbytes best=0
    bbytes="$(stat -c%s "$bin")"
    tbytes="$(text_size "$bin")"; tbytes="${tbytes:-0}"
    local run t0 t1
    for run in $(seq 1 "$RUNS"); do
        t0=$(date +%s%N)
        LD_LIBRARY_PATH="$MANTIQ" "$bin" > "/tmp/opencode/portstress_${name}.out" 2>&1
        local rc=$?
        t1=$(date +%s%N)
        if [ "$rc" != "0" ]; then
            echo "$name,$bbytes,$tbytes,RUN-FAIL-$rc,$RUNS,$VER,$COMMIT" >> "$OUT"
            return 1
        fi
        local dt=$((t1 - t0))
        if [ "$best" = "0" ] || [ "$dt" -lt "$best" ]; then best="$dt"; fi
    done
    echo "$name,$bbytes,$tbytes,$best,$RUNS,$VER,$COMMIT" >> "$OUT"
}

cat "$HERE/rf_override.nz" "$HERE/portstress.nz" > /tmp/opencode/portstress_rf.nz
cat "$HERE/rf_override.nz" "$HERE/portstress_deep.nz" > /tmp/opencode/portstress_rf_deep.nz

build_run leak      "$HERE/portstress.nz"
build_run rf        "/tmp/opencode/portstress_rf.nz"
build_run leak_deep "$HERE/portstress_deep.nz"
build_run rf_deep   "/tmp/opencode/portstress_rf_deep.nz"

cat "$OUT"
