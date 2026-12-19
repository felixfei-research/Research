#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]]
here=$(cd -- "$(dirname -- "$0")" && pwd -P)
deps=$(cd -- "$1" && pwd -P)
parent=$(dirname "$here")
lean=$(command -v -- "${LEAN_BIN:-lean}")
[[ "$("$lean" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
(cd "$here"; shasum -a 256 -c SHA256SUMS)
while read -r name rev; do
  p="$deps/$name"
  [[ "$(git -C "$p" rev-parse HEAD)" == "$rev" ]]
  git -C "$p" diff --quiet HEAD --
done < "$here/DEPENDENCIES.txt"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out"
for p in "$deps"/*; do
  if [[ -d "$p/.lake/build/lib/lean" ]]; then
    LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"
  fi
done
while read -r rel sha; do
  file="$parent/$rel"
  [[ "$(git hash-object "$file")" == "$sha" ]]
  cp -- "$file" "$out/"
done <<'PINS'
lean-alternating-epimorphisms/OrbifoldAlternating.lean d6be871d7e0b25f5523fbfedbf1bf07d90f4415d
lean-bad-epimorphism-proportion/OrbifoldBad.lean 847417dc35d08bb9d6029c7ca707350fd5f94399
lean-core-full-normalizer/OrbifoldCore.lean 335ed9331004c7908092b983aadad944ce594c72
lean-relative-algebraic/OrbifoldRelative.lean 2bcaee09b078b79a596ce9d7702d2f3cab8ef534
PINS
cp -- "$here/OrbifoldPhysical.lean" "$here/OrbifoldPhysicalFamily.lean" "$out/"
cd -- "$out"
for m in OrbifoldAlternating OrbifoldBad OrbifoldCore OrbifoldRelative OrbifoldPhysical; do
  "$lean" -j1 -s65536 -o "$m.olean" "$m.lean"
done
"$lean" -j1 -s65536 OrbifoldPhysicalFamily.lean | tee audit.log
for name in actual_relative_partII_physical_family actual_isometry_quotient actual_deck_transitive_on_fiber; do
  grep -Fxq "'OrbifoldPhysical.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
done
