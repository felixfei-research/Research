#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?Set exact Lean 4.24.0 binary}"
: "${MATHLIB_PACKAGES:?Set exact prepared .lake/packages}"
: "${P12_BASE_OLEANS:?Set verified exact P.12 graph replay output}"
: "${P12_UNIVERSAL_OLEANS:?Set verified exact P.12 universal replay output}"
: "${FEEDBACK_OLEANS:?Set verified exact §4.1 replay output}"
: "${H4_SOURCE:?Set exact H.4 sources}"
: "${H4_OLEANS:?Set verified exact H.4 replay output}"
: "${DYSON_SOURCE:?Set exact Dyson necessity sources}"
: "${DYSON_OLEANS:?Set verified exact Dyson necessity replay output}"
test "$("$LEAN_BIN" --short-version)" = 4.24.0
test "$("$LEAN_BIN" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
test "$(git -C "$MATHLIB_PACKAGES/mathlib" rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
test "$(git hash-object "$H4_SOURCE/MZObservedTheorem3Draft.lean")" = 6353c26728f080ad177e450826352097e3481c84
test "$(git hash-object "$H4_SOURCE/VerifyObservedH4.lean")" = 2a5e2765a4c687a0b50eca5ef3337d2db3f063da
test "$(git hash-object "$DYSON_SOURCE/MZRawDysonNecessity.lean")" = 196f022a27502f7e3fa870f0d0d44dd8c4711382
test "$(git hash-object "$DYSON_SOURCE/../lean-raw-range-necessity/MZRawRangeNecessity.lean")" = c314e7b3c441a975ba945ea21233d2252e40ed02
test -f "$H4_OLEANS/MZObservedTheorem3Draft.olean"
test -f "$DYSON_OLEANS/MZRawDysonNecessity.olean"
test -f "$DYSON_OLEANS/MZRawRangeNecessity.olean"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$H4_OLEANS/VerifyObservedH4.log")" = 6
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$H4_OLEANS/VerifyObservedH4.log"
while IFS=' ' read -r hash path; do test "$(git hash-object "$path")" = "$hash"; done < source-git-blobs.txt
out="$(mktemp -d "${TMPDIR:-/tmp}/mz-observed-h5-replay.XXXXXX")"
echo "Isolated compiler output: $out"
export LEAN_PATH="$out:$H4_OLEANS:$FEEDBACK_OLEANS:$P12_UNIVERSAL_OLEANS:$P12_BASE_OLEANS:$DYSON_OLEANS:$(find -L "$MATHLIB_PACKAGES" -type d -path '*/build/lib/lean' -print | paste -sd: -)"
while read -r m; do
  "$LEAN_BIN" -j1 -s65536 -o "$out/$m.olean" "$m.lean" >"$out/$m.log" 2>&1 ||
    { cat "$out/$m.log"; exit 1; }
done < build-order.txt
cat "$out/VerifyObservedH5.log"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/VerifyObservedH5.log")" = 5
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$out/VerifyObservedH5.log"
