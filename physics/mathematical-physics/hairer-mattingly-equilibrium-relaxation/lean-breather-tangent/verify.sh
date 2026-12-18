#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]] || { echo "Usage: $0 /path/to/.lake/packages" >&2; exit 2; }
root="$(cd -- "$(dirname -- "$0")" && pwd -P)"
deps="$(cd -- "$1" && pwd -P)"
lean="${LEAN_BIN:-lean}"
lean="$(command -v -- "$lean")"
[[ "$("$lean" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
upstream="${HAIRER_BREATHER_DIR:-$root/../lean-finite-breather-tails}"
[[ "$(git hash-object "$upstream/HairerBreather.lean")" == b3be62b6e6bbc0f0f73ab12bccb3f80146968ded ]]
[[ "$(git hash-object "$root/VerifyHairerBreatherParam.lean")" == 6c9b68e7a7f517d0fa5a16f526147d806adc63a5 ]]
[[ "$(git hash-object "$root/DEPENDENCIES.txt")" == df3dfaa18f405d7b364b2d17c539a51f9c5c57b8 ]]
[[ "$(git hash-object "$root/lean-toolchain")" == c00a53503cc3cc776c290056ed21ce7e5d80b083 ]]
[[ "$(git hash-object "$root/HairerBreatherParam.lean")" == 513c4214fceec5656f2f8dde8a856b65c253417e ]]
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
done < "$root/DEPENDENCIES.txt"
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
cp -- "$upstream/HairerBreather.lean" "$root/HairerBreatherParam.lean" "$root/VerifyHairerBreatherParam.lean" "$out/"
cd -- "$out"
export LEAN_PATH="$out:$(IFS=:; echo "${libs[*]}")"
"$lean" -j1 -s65536 -o HairerBreather.olean HairerBreather.lean
"$lean" -j1 -s65536 -o HairerBreatherParam.olean HairerBreatherParam.lean
"$lean" -j1 -s65536 VerifyHairerBreatherParam.lean | tee audit.log
LC_ALL=C tr '\n' ' ' < audit.log | LC_ALL=C tr -s ' ' > audit.flat
for thm in actual_differentiated_half actual_all_finite_chain_breather_tangent_C2; do
  expected="'HairerBreatherParam.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]"
  grep -Fq "$expected" audit.flat
  printf '%s\n' "$expected"
done
