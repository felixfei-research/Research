#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?Set LEAN_BIN to exact Lean 4.24.0 binary}"
: "${MATHLIB_PACKAGES:?Set MATHLIB_PACKAGES to exact prepared .lake/packages}"
test "$("$LEAN_BIN" --short-version)" = 4.24.0
test "$("$LEAN_BIN" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
test "$(git -C "$MATHLIB_PACKAGES/mathlib" rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
out="$(mktemp -d "${TMPDIR:-/tmp}/mz-p12-graph-replay.XXXXXX")"
echo "Isolated compiler output: $out"
export LEAN_PATH="$out:$(find -L "$MATHLIB_PACKAGES" -type d -path '*/build/lib/lean' -print | paste -sd: -)"
while IFS= read -r m; do
  "$LEAN_BIN" -j1 -s65536 -o "$out/$m.olean" "$m.lean" >"$out/$m.log" 2>&1 ||
    { cat "$out/$m.log"; exit 1; }
done < modules.txt
cat "$out/VerifyP12Graph.log"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/VerifyP12Graph.log")" = 10
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$out/VerifyP12Graph.log"
