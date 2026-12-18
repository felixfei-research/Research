#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?Set exact Lean 4.24.0 binary}"
: "${MATHLIB_PACKAGES:?Set exact prepared .lake/packages}"
: "${P12_BASE_OLEANS:?Set verified exact P.12 graph replay output}"
: "${P12_UNIVERSAL_OLEANS:?Set verified exact P.12 universal replay output}"
: "${FEEDBACK_SOURCE:?Set exact public finite-observation section 4.1 sources}"
: "${FEEDBACK_OLEANS:?Set verified section 4.1 replay output}"
test "$("$LEAN_BIN" --short-version)" = 4.24.0
test "$("$LEAN_BIN" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
test "$(git -C "$MATHLIB_PACKAGES/mathlib" rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
test "$(git hash-object "$FEEDBACK_SOURCE/MZFeedbackLemma41Draft.lean")" = ba897308c7f8643feba092201817c7e6e59d8c10
test "$(git hash-object "$FEEDBACK_SOURCE/VerifyFeedbackLemma41.lean")" = 27d6ad2f403a80aa4f7fd31989bca82d694c41a2
test -f "$P12_BASE_OLEANS/MZFilteredP12GraphEndpointDraft.olean"
test -f "$P12_UNIVERSAL_OLEANS/MZFilteredP12UniversalDraft.olean"
test -f "$FEEDBACK_OLEANS/MZFeedbackLemma41Draft.olean"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$P12_BASE_OLEANS/VerifyP12Graph.log")" = 10
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$P12_UNIVERSAL_OLEANS/VerifyP12Universal.log")" = 4
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$FEEDBACK_OLEANS/VerifyFeedbackLemma41.log")" = 6
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$P12_BASE_OLEANS/VerifyP12Graph.log" "$P12_UNIVERSAL_OLEANS/VerifyP12Universal.log" "$FEEDBACK_OLEANS/VerifyFeedbackLemma41.log"
while IFS=' ' read -r hash path; do test "$(git hash-object "$path")" = "$hash"; done < source-git-blobs.txt
out="$(mktemp -d "${TMPDIR:-/tmp}/mz-observed-h4-replay.XXXXXX")"
echo "Isolated compiler output: $out"
export LEAN_PATH="$out:$FEEDBACK_OLEANS:$P12_UNIVERSAL_OLEANS:$P12_BASE_OLEANS:$(find -L "$MATHLIB_PACKAGES" -type d -path '*/build/lib/lean' -print | paste -sd: -)"
while read -r m; do
  "$LEAN_BIN" -j1 -s65536 -o "$out/$m.olean" "$m.lean" >"$out/$m.log" 2>&1 ||
    { cat "$out/$m.log"; exit 1; }
done < build-order.txt
cat "$out/VerifyObservedH4.log"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/VerifyObservedH4.log")" = 6
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$out/VerifyObservedH4.log"
