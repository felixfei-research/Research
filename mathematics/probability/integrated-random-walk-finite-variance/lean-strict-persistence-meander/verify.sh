#!/usr/bin/env bash
set -euo pipefail
D="$(cd -- "$(dirname -- "$0")" && pwd)"
: "${LEAN:?Set LEAN to the pinned Lean executable}"
: "${MATHLIB:?Set MATHLIB to the pinned mathlib checkout with built dependencies}"
P="${PROVIDER:-"$D/../lean-positive-harmonic-normalization"}"
test "$(git -C "$MATHLIB" rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
"$LEAN" --version | grep -F '797c613eb9b6'
T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT
export LEAN_PATH="$T:$(for p in "$MATHLIB" "$(dirname -- "$MATHLIB")"/*; do lib="$p/.lake/build/lib/lean"; if [ -d "$lib" ]; then printf '%s\n' "$lib"; fi; done | paste -sd: -)"
while read -r sha source; do
  test "$(git hash-object "$P/$source")" = "$sha"
  cp "$P/$source" "$T/$source"
  (cd "$T"; "$LEAN" -j1 -s65536 -o "${source%.lean}.olean" "$source")
done <"$D/providers.txt"
for module in IRWEndpointKernel IRWEndpointScaling IRWBrownianEntrance IRWCompactSplit IRWEndpointTransfer IRWActualEndpoint; do
  cp "$D/$module.lean" "$T/$module.lean"
  (cd "$T"; "$LEAN" -j1 -s65536 -o "$module.olean" "$module.lean")
done
cp "$D/IRWVerify.lean" "$T/IRWVerify.lean"
(cd "$T"; "$LEAN" -j1 -s65536 IRWVerify.lean)
