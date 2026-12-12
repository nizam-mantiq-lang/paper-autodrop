#!/usr/bin/env bash
# Compile the calculus, reject proof placeholders, and retain axiom audits.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
TMP=/tmp/opencode/autodrop-formal-check.lean
OUT="$ROOT/data/formal_verification.txt"
mkdir -p "$ROOT/data" /tmp/opencode
cp "$HERE/Calculus.lean" "$TMP"
cat >> "$TMP" <<'EOF'

#check AutoDrop.thm1a
#check AutoDrop.thm1b
#check AutoDrop.thm1d
#check AutoDrop.thm1c
#check AutoDrop.thm2
#check AutoDrop.thmC_p1_two_owners
#check AutoDrop.execB_preserves_scope
#check AutoDrop.execB_preserves

#print axioms AutoDrop.thm1a
#print axioms AutoDrop.thm1b
#print axioms AutoDrop.thm1d
#print axioms AutoDrop.thm1c
#print axioms AutoDrop.thm2
#print axioms AutoDrop.thmD_p1
#print axioms AutoDrop.thmD_p4
#print axioms AutoDrop.thmD_p5
#print axioms AutoDrop.thmA_p1
#print axioms AutoDrop.thmA_p4
#print axioms AutoDrop.thmA_p5
#print axioms AutoDrop.thmB_p1
#print axioms AutoDrop.thmB_p4
#print axioms AutoDrop.thmB_p5
#print axioms AutoDrop.thmC_p1
#print axioms AutoDrop.thmC_p4
#print axioms AutoDrop.thmC_p5
#print axioms AutoDrop.bindRC_idx_aliases
#print axioms AutoDrop.thmC_p1_two_owners
#print axioms AutoDrop.execB_preserves_scope
#print axioms AutoDrop.execB_preserves
EOF

if grep -nE '^[[:space:]]*(axiom|sorry|admit)([[:space:]]|$)|:=[[:space:]]*sorry([[:space:]]|$)' "$HERE/Calculus.lean"; then
    echo "proof placeholder or user axiom found" >&2
    exit 1
fi

{
    lean --version
    printf 'source_sha256='
    sha256sum "$HERE/Calculus.lean" | awk '{print $1}'
    printf 'placeholder_count=0\n'
    lean "$TMP"
} > "$OUT" 2>&1
cat "$OUT"
