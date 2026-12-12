#!/usr/bin/env bash
# Reproduce one corpus configuration with durable logs and provenance.
#
# Usage:
#   NIZAM_BIN=/path/nizam MANTIQ=/path/source VARIANT=clean \
#     bash code/corpus/run_corpus.sh MODE
#
# Modes: base, asan, mut_base, mut_asan, rf_base, rf_asan,
#        rf_mut_base, rf_mut_asan, rf_fixed_base, rf_fixed_asan.
# base/asan and mut_base/mut_asan use leak mode. rf_* uses the probes'
# real-free override. The caller selects the clean, M01, or fixed compiler.

set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$HERE/../.." && pwd)"
MODE="${1:-base}"
case "$MODE" in
    base|asan|mut_base|mut_asan|rf_base|rf_asan|rf_mut_base|rf_mut_asan|rf_fixed_base|rf_fixed_asan) ;;
    *) echo "unknown mode: $MODE" >&2; exit 2 ;;
esac

OUT="$REPO_ROOT/data/corpus_$MODE.csv"
RAW="$REPO_ROOT/data/raw/corpus"
mkdir -p "$REPO_ROOT/data" "$RAW"

NIZAM_BIN="${NIZAM_BIN:-$HOME/.local/share/nizam-tools/nizam-new}"
MANTIQ="${MANTIQ:-$REPO_ROOT/../mantiq}"
VARIANT="${VARIANT:-clean}"
ZIG14="${ZIG14:-/home/red-x/zig14/zig-x86_64-linux-0.14.1/zig}"
export NIZAM_STD_PATH="${NIZAM_STD_PATH:-$MANTIQ}"
export CPATH="${MANTIQ}/vendor:${MANTIQ}:${CPATH:-}"

ALLOCATOR=real-free
case "$MODE" in base|asan|mut_base|mut_asan) ALLOCATOR=leak ;; esac
INSTRUMENTATION=plain
case "$MODE" in
    *asan)
        INSTRUMENTATION=asan-lsan
        export PATH="$HERE/../asan/zigshim:$HERE/../asan/clangshim:$PATH"
        export ASAN_OPTIONS="${ASAN_OPTIONS:-detect_leaks=1:exitcode=1}"
        export LSAN_OPTIONS="${LSAN_OPTIONS:-report_objects=1}"
        ;;
esac
export ZIG14
export LD_LIBRARY_PATH="${MANTIQ}:${LD_LIBRARY_PATH:-}"

VER="$("$NIZAM_BIN" version 2>/dev/null | head -1)"
COMMIT="$(git -C "$MANTIQ" rev-parse --short=7 HEAD 2>/dev/null || echo unknown)"
COMPILER_SHA="$(sha256sum "$NIZAM_BIN" | awk '{print $1}')"
ENV_JSON="$REPO_ROOT/data/environment_corpus_$MODE.json"
python3 "$REPO_ROOT/code/record_environment.py" \
    --output "$ENV_JSON" --experiment "corpus_$MODE" \
    --compiler "$NIZAM_BIN" --source "$MANTIQ" --variant "$VARIANT"

printf '%s\n' 'probe,exit,mode,allocator,instrumentation,ver,commit,variant,compiler_sha256,raw_output' > "$OUT"
printf '# recorded=%s environment=%s compiler=%s\n' \
    "$(date -Iseconds)" "data/$(basename "$ENV_JSON")" "$NIZAM_BIN" >> "$OUT"

for p in "$HERE"/p*.nz; do
    name="$(basename "$p" .nz)"
    bin="/tmp/opencode/corpus_${name}_${MODE}"
    src="/tmp/opencode/corpus_${name}_${MODE}.nz"
    build_log="$RAW/${name}_${MODE}.build.txt"
    run_log="$RAW/${name}_${MODE}.out.txt"
    rm -f "$bin"

    if [ "$ALLOCATOR" = leak ]; then
        # The canonical probes contain a real-free override. For leak-mode
        # runs, replace only its final free call with a return, retaining
        # the null and arena checks. Fail if the expected line is absent.
        if ! grep -q '^    free(ptr_val)$' "$p"; then
            echo "missing allocator override in $p" >&2
            exit 3
        fi
        sed 's/^    free(ptr_val)$/    return/' "$p" > "$src"
    else
        cp "$p" "$src"
    fi

    "$NIZAM_BIN" build "$src" -o "$bin" --no-cache --lib-dir "$MANTIQ" \
        > "$build_log" 2>&1
    build_rc=$?
    if [ "$build_rc" != 0 ]; then
        cp "$build_log" "$run_log"
        rel="data/raw/corpus/$(basename "$run_log")"
        printf '%s,BUILD-FAIL-%s,%s,%s,%s,%s,%s,%s,%s,%s\n' \
            "$name" "$build_rc" "$MODE" "$ALLOCATOR" "$INSTRUMENTATION" \
            "$VER" "$COMMIT" "$VARIANT" "$COMPILER_SHA" "$rel" >> "$OUT"
        continue
    fi

    timeout 60 "$bin" > "$run_log" 2>&1
    rc=$?
    rel="data/raw/corpus/$(basename "$run_log")"
    printf '%s,%s,%s,%s,%s,%s,%s,%s,%s,%s\n' \
        "$name" "$rc" "$MODE" "$ALLOCATOR" "$INSTRUMENTATION" \
        "$VER" "$COMMIT" "$VARIANT" "$COMPILER_SHA" "$rel" >> "$OUT"
done

cat "$OUT"
