#!/usr/bin/env bash
# Create clean, M01, and fixed worktrees and rebuild the two custom compilers.
# The clean compiler is the committed two-generation v0.2.0 release seed.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"
MANTIQ_REPO="${MANTIQ_REPO:-$ROOT/../mantiq}"
WORK_ROOT="${WORK_ROOT:-/tmp/opencode/autodrop-repro}"
ZIG14="${ZIG14:-/home/red-x/zig14/zig-x86_64-linux-0.14.1/zig}"

for dir in clean m01 fixed; do
    if [ -e "$WORK_ROOT/$dir" ]; then
        echo "refusing to overwrite $WORK_ROOT/$dir; choose a new WORK_ROOT" >&2
        exit 2
    fi
done
mkdir -p "$WORK_ROOT"
git -C "$MANTIQ_REPO" worktree add --detach "$WORK_ROOT/clean" 91a43d2
git -C "$MANTIQ_REPO" worktree add --detach "$WORK_ROOT/m01" 91a43d2
git -C "$MANTIQ_REPO" worktree add --detach "$WORK_ROOT/fixed" 07ef273
git -C "$WORK_ROOT/m01" apply "$ROOT/code/mutation/mut01_is_aliasing_init_off.patch"

prepare() {
    local dir="$1"
    cp "$dir/bootstrap/libtree-sitter-mantiq.so" "$dir/bootstrap/libtree-sitter-mantiq.a" "$dir/"
    patchelf --set-soname libtree-sitter-mantiq.so "$dir/libtree-sitter-mantiq.so"
}

build_gen2() {
    local dir="$1" output="$2"
    prepare "$dir"
    (
        cd "$dir"
        export CPATH="$PWD/vendor:$PWD:${CPATH:-}"
        export LD_LIBRARY_PATH="$PWD:${LD_LIBRARY_PATH:-}"
        export PATH="$(dirname "$ZIG14"):$PATH"
        ulimit -s unlimited 2>/dev/null || ulimit -s 65535 2>/dev/null || true
        ./bootstrap/nizam-linux-x86_64 build src/main.nz -o nizam-gen1 --lib-dir "$PWD" --no-cache
        ./nizam-gen1 build probes/canary.nz -o canary-gen1 --lib-dir "$PWD" --no-cache
        test "$(./canary-gen1)" = "canary: r1=89 r2=147 v=49 s=hello sb=10"
        ./nizam-gen1 build src/main.nz -o "$output" --lib-dir "$PWD" --no-cache
        patchelf --set-rpath '$ORIGIN:$ORIGIN/../lib/mantiq' "$output"
        "./$output" version
    )
}

prepare "$WORK_ROOT/clean"
build_gen2 "$WORK_ROOT/m01" nizam-m01
build_gen2 "$WORK_ROOT/fixed" nizam-pin

MANIFEST="$ROOT/data/pinned_compilers.csv"
mkdir -p "$ROOT/data"
printf 'variant,source,source_revision,compiler,compiler_version,compiler_sha256\n' > "$MANIFEST"
for spec in \
    "clean|$WORK_ROOT/clean|$WORK_ROOT/clean/bootstrap/nizam-linux-x86_64" \
    "M01|$WORK_ROOT/m01|$WORK_ROOT/m01/nizam-m01" \
    "p4-p5-fixes|$WORK_ROOT/fixed|$WORK_ROOT/fixed/nizam-pin"; do
    IFS='|' read -r variant source compiler <<< "$spec"
    revision="$(git -C "$source" rev-parse HEAD)"
    version="$("$compiler" version | head -1)"
    sha="$(sha256sum "$compiler" | awk '{print $1}')"
    printf '%s,%s,%s,%s,%s,%s\n' "$variant" "$source" "$revision" "$compiler" "$version" "$sha" >> "$MANIFEST"
done
cat "$MANIFEST"
