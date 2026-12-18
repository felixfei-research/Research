#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]] || { echo "Usage: $0 /absolute/path/to/.lake/packages" >&2; exit 2; }
root="$(cd -- "$(dirname -- "$0")" && pwd -P)"
base="$(cd -- "$root/../lean-raw-range-necessity" && pwd -P)"
dyson="$(cd -- "$root/../lean-dyson-necessity" && pwd -P)"
raws="$(cd -- "$root/../lean-raw-range-sufficiency" && pwd -P)"
hidden="$(cd -- "$root/../lean-hidden-dyson-sufficiency" && pwd -P)"
ambient="$(cd -- "$root/../lean-ambient-dyson-necessity" && pwd -P)"
asuff="$(cd -- "$root/../lean-ambient-dyson-sufficiency" && pwd -P)"
deps="$(cd -- "$1" && pwd -P)"
lean="${LEAN_BIN:-lean}"
lean="$(command -v -- "$lean")"
[[ "$("$lean" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ "$(git hash-object "$base/MZRawRangeNecessity.lean")" == c314e7b3c441a975ba945ea21233d2252e40ed02 ]]
[[ "$(git hash-object "$base/DEPENDENCIES.txt")" == df3dfaa18f405d7b364b2d17c539a51f9c5c57b8 ]]
[[ "$(git hash-object "$dyson/MZRawDysonNecessity.lean")" == 196f022a27502f7e3fa870f0d0d44dd8c4711382 ]]
[[ "$(git hash-object "$raws/MZRawRangeSufficiency.lean")" == 29a53d70b1f522a40c0e9e235c08c40b964f9780 ]]
[[ "$(git hash-object "$hidden/MZHiddenDysonSufficiency.lean")" == 15e633ee041df73312e3319d7f84feb256eb6c01 ]]
[[ "$(git hash-object "$ambient/MZAmbientDataNecessity.lean")" == d2c4685c9f60b3e0ffde9754f8d4c36820ab3162 ]]
[[ "$(git hash-object "$asuff/MZAmbientDysonSufficiency.lean")" == 4329575e978b2d5526332be72107040d4f319733 ]]
[[ "$(git hash-object "$root/MZRawAmbientSufficiency.lean")" == a4b93da9821a38a5eff57c01932ea4d666433222 ]]
[[ "$(git hash-object "$root/Verify.lean")" == a186882fafa8677444bd3fb683e3aaeaeab06335 ]]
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
out="$(mktemp -d "${TMPDIR:-/tmp}/mz-raw-ambient-sufficiency.XXXXXX")"
trap 'rm -rf -- "$out"' EXIT
cp -- "$base/MZRawRangeNecessity.lean" "$dyson/MZRawDysonNecessity.lean" "$raws/MZRawRangeSufficiency.lean" "$hidden/MZHiddenDysonSufficiency.lean" "$ambient/MZAmbientDataNecessity.lean" "$asuff/MZAmbientDysonSufficiency.lean" "$root/MZRawAmbientSufficiency.lean" "$root/Verify.lean" "$out/"
cd -- "$out"
export LEAN_PATH="$out:$(IFS=:; echo "${libs[*]}")"
for mod in MZRawRangeNecessity MZRawDysonNecessity MZRawRangeSufficiency MZHiddenDysonSufficiency MZAmbientDataNecessity MZAmbientDysonSufficiency MZRawAmbientSufficiency; do
  "$lean" -j1 -s65536 -o "$mod.olean" "$mod.lean"
done
"$lean" -j1 -s65536 Verify.lean | tee audit.log
for thm in theorem1_raw_ambient_sufficiency correction_raw; do
  grep -Fx "'MZRawAmbientSuff.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
done
