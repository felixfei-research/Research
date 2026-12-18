#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?Set LEAN_BIN to exact Lean 4.24.0 binary}"
: "${MATHLIB_PACKAGES:?Set MATHLIB_PACKAGES to exact prepared .lake/packages}"
: "${P12_BASE_SOURCE:?Set P12_BASE_SOURCE to exact public lean-p12-graph sources}"
: "${P12_BASE_OLEANS:?Set P12_BASE_OLEANS to verified output of exact public lean-p12-graph replay}"
: "${P12_UNIVERSAL_SOURCE:?Set P12_UNIVERSAL_SOURCE to the exact P.12 universal addendum source directory}"
: "${P12_UNIVERSAL_OLEANS:?Set P12_UNIVERSAL_OLEANS to verified output of exact P.12 universal addendum replay}"
test "$("$LEAN_BIN" --short-version)" = 4.24.0
test "$("$LEAN_BIN" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
test "$(git -C "$MATHLIB_PACKAGES/mathlib" rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
test "$(git hash-object "$P12_BASE_SOURCE/MZFilteredP12GraphEndpointDraft.lean")" = 6b04a22d94652f099724f08088efb1d75a848cb7
test "$(git hash-object "$P12_BASE_SOURCE/VerifyP12Graph.lean")" = 68c9fa3332e39d58c26257a245ac16ba97965de6
test "$(git hash-object "$P12_UNIVERSAL_SOURCE/MZFilteredP12UniversalDraft.lean")" = b8cb32574c61556624b9731d251b1bd7b08db693
test "$(git hash-object "$P12_UNIVERSAL_SOURCE/VerifyP12Universal.lean")" = 30eef2de594c3203f38eccdf1445d629fdbc5411
test -f "$P12_BASE_OLEANS/MZFilteredP12GraphEndpointDraft.olean"
test -f "$P12_UNIVERSAL_OLEANS/MZFilteredP12UniversalDraft.olean"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$P12_BASE_OLEANS/VerifyP12Graph.log")" = 10
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$P12_UNIVERSAL_OLEANS/VerifyP12Universal.log")" = 4
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$P12_BASE_OLEANS/VerifyP12Graph.log" "$P12_UNIVERSAL_OLEANS/VerifyP12Universal.log"
while IFS=' ' read -r hash path; do test "$(git hash-object "$path")" = "$hash"; done < source-git-blobs.txt
out="$(mktemp -d "${TMPDIR:-/tmp}/mz-feedback-lemma41-replay.XXXXXX")"
echo "Isolated compiler output: $out"
export LEAN_PATH="$out:$P12_UNIVERSAL_OLEANS:$P12_BASE_OLEANS:$(find -L "$MATHLIB_PACKAGES" -type d -path '*/build/lib/lean' -print | paste -sd: -)"
while read -r m; do
  "$LEAN_BIN" -j1 -s65536 -o "$out/$m.olean" "$m.lean" >"$out/$m.log" 2>&1 ||
    { cat "$out/$m.log"; exit 1; }
done < build-order.txt
cat "$out/VerifyFeedbackLemma41.log"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/VerifyFeedbackLemma41.log")" = 6
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$out/VerifyFeedbackLemma41.log"
