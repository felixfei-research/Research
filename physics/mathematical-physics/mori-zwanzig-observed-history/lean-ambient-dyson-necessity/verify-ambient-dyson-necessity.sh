#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]] || { echo "Usage: $0 /absolute/path/to/.lake/packages" >&2; exit 2; }
root="$(cd -- "$(dirname -- "$0")" && pwd -P)"
base="$(cd -- "$root/../lean-raw-range-necessity" && pwd -P)"
dyson="$(cd -- "$root/../lean-dyson-necessity" && pwd -P)"
deps="$(cd -- "$1" && pwd -P)"
lean="${LEAN_BIN:-lean}"
lean="$(command -v -- "$lean")"
[[ "$("$lean" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ "$(git hash-object "$base/MZRawRangeNecessity.lean")" == c314e7b3c441a975ba945ea21233d2252e40ed02 ]]
[[ "$(git hash-object "$base/DEPENDENCIES.txt")" == df3dfaa18f405d7b364b2d17c539a51f9c5c57b8 ]]
[[ "$(git hash-object "$dyson/MZRawDysonNecessity.lean")" == 196f022a27502f7e3fa870f0d0d44dd8c4711382 ]]
[[ "$(git hash-object "$root/MZAmbientDataNecessity.lean")" == d2c4685c9f60b3e0ffde9754f8d4c36820ab3162 ]]
[[ "$(git hash-object "$root/Verify.lean")" == ed9b4194c2830149cf6710dea2b0f29633baaf56 ]]
libs=()
while read -r name rev; do
  p="$deps/$name"
  [[ "$(git -C "$p" rev-parse HEAD)" == "$rev" ]]
  git -C "$p" diff --quiet HEAD --
  if test -d "$p/.lake/build/lib/lean"; then
    libs+=("$p/.lake/build/lib/lean")
  elif [[ "$name" != Cli ]]; then
    echo "Prepared artifacts missing for $name" >&2
    exit 1
  fi
done < "$base/DEPENDENCIES.txt"
out="$(mktemp -d "${TMPDIR:-/tmp}/mz-ambient-necessity.XXXXXX")"
trap 'rm -rf -- "$out"' EXIT
cp -- "$base/MZRawRangeNecessity.lean" "$dyson/MZRawDysonNecessity.lean" "$root/MZAmbientDataNecessity.lean" "$root/Verify.lean" "$out/"
cd -- "$out"
export LEAN_PATH="$out:$(IFS=:; echo "${libs[*]}")"
for mod in MZRawRangeNecessity MZRawDysonNecessity MZAmbientDataNecessity; do
  "$lean" -j1 -s65536 -o "$mod.olean" "$mod.lean"
done
"$lean" -j1 -s65536 Verify.lean | tee audit.log
for thm in theorem1_full_ambient_dyson_necessity lift_classical_correction; do
  grep -Fx "'MZAmbient.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
done
