#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]] || { echo "Usage: $0 /absolute/path/to/.lake/packages" >&2; exit 2; }
root="$(cd -- "$(dirname -- "$0")" && pwd -P)"
deps="$(cd -- "$1" && pwd -P)"
lean="${LEAN_BIN:-lean}"
lean="$(command -v -- "$lean")"
[[ "$("$lean" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ "$(git hash-object "$root/MZRawRangeNecessity.lean")" == c314e7b3c441a975ba945ea21233d2252e40ed02 ]]
[[ "$(git hash-object "$root/Verify.lean")" == 9269a0050d3618856889c50c2b8f64edd226a7ce ]]
expected='Cli 91c18fa62838ad0ab7384c03c9684d99d306e1da
LeanSearchClient 99657ad92e23804e279f77ea6dbdeebaa1317b98
Qq dea6a3361fa36d5a13f87333dc506ada582e025c
aesop 725ac8cd67acd70a7beaf47c3725e23484c1ef50
batteries 8da40b72fece29b7d3fe3d768bac4c8910ce9bee
importGraph d768126816be17600904726ca7976b185786e6b9
mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7
plausible dfd06ebfe8d0e8fa7faba9cb5e5a2e74e7bd2805
proofwidgets 556caed0eadb7901e068131d1be208dd907d07a2'
[[ "$(cat "$root/DEPENDENCIES.txt")" == "$expected" ]]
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
done <<< "$expected"
out="$(mktemp -d "${TMPDIR:-/tmp}/mz-raw-range.XXXXXX")"
trap 'rm -rf -- "$out"' EXIT
cp -- "$root/MZRawRangeNecessity.lean" "$root/Verify.lean" "$out/"
cd -- "$out"
export LEAN_PATH="$out:$(IFS=:; echo "${libs[*]}")"
"$lean" -j1 -s65536 -o MZRawRangeNecessity.olean MZRawRangeNecessity.lean
"$lean" -j1 -s65536 Verify.lean | tee audit.log
grep -Fx "'MZRaw.theorem1_raw_range_necessity' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
