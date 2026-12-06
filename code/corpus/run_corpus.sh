#!/usr/bin/env bash
# Corpus replay runner (RQ1 raw data + eval §1).
#
# Builds each corpus probe with the PINNED mantiq build and records
# exit status + mode into data/corpus_<mode>.csv.
#
# Usage:
#   bash code/corpus/run_corpus.sh <mode>          # mode: base|asan
#
# Modes:
#   base — plain binaries (promoted toolchain behavior).
#   asan — ASan-instrumented probe binaries (a zigshim that injects
#          -fsanitize=address into the probe link; the compiler itself
#          is not instrumented — the bug lives in the probe's drop
#          glue). Requires a build with the fix under test REVERTED to
#          show errors; with fixes active, ASan reports LEAKS (the
#          suppressed drops).
#
# Conventions: every output records the compiler's `nizam version`, the
# mantiq commit, and the toolchain binary used. No hand-copied numbers.

set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$HERE/../.." && pwd)"
MODE="${1:-base}"
OUT="$REPO_ROOT/data/corpus_$MODE.csv"
mkdir -p "$REPO_ROOT/data"

# Pinned toolchain: promoted chain-green build by default.
NIZAM_BIN="${NIZAM_BIN:-$HOME/.local/share/nizam-tools/nizam-new}"
MANTIQ="${MANTIQ:-$REPO_ROOT/../mantiq}"
# Import resolution: the distribution fallback probes NIZAM_STD_PATH
# (sema.nz load_imported_module), then the compiler's baked-in lib dir.
export NIZAM_STD_PATH="${NIZAM_STD_PATH:-$MANTIQ}"
# The link step compiles tree_sitter_helper.c, which includes
# tree_sitter/api.h from the lib dir's vendor tree (zig cc honors
# CPATH).
export CPATH="${MANTIQ}/vendor:${MANTIQ}:${CPATH:-}"

echo "probe,exit,mode,ver,commit" > "$OUT"
VER="$("$NIZAM_BIN" version 2>/dev/null | head -1)"
COMMIT="$(git -C "$MANTIQ" rev-parse --short=7 HEAD 2>/dev/null || echo unknown)"
echo "# mode=$MODE ver=$VER commit=$COMMIT bin=$NIZAM_BIN $(date -Iseconds)" >> "$OUT"

for p in "$HERE"/p*.nz; do
    name="$(basename "$p" .nz)"
    bin="/tmp/opencode/corpus_${name}_${MODE}"
    rm -f "$bin"
    if ! "$NIZAM_BIN" build "$p" -o "$bin" --no-cache --lib-dir "$MANTIQ" > "/tmp/opencode/corpus_${name}_${MODE}.log" 2>&1; then
        echo "$name,BUILD-FAIL,$MODE,$VER,$COMMIT" >> "$OUT"
        continue
    fi
    LD_LIBRARY_PATH="$MANTIQ" timeout 60 "$bin" > "/tmp/opencode/corpus_${name}_${MODE}.out" 2>&1
    echo "$name,$?,$MODE,$VER,$COMMIT" >> "$OUT"
done
cat "$OUT"
