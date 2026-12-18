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
[[ "$(git hash-object "$root/VerifyHairerCriticalBath.lean")" == 79b10755665266921e671c64a107a1f3f876140b ]]
[[ "$(git hash-object "$root/DEPENDENCIES.txt")" == df3dfaa18f405d7b364b2d17c539a51f9c5c57b8 ]]
[[ "$(git hash-object "$root/lean-toolchain")" == c00a53503cc3cc776c290056ed21ce7e5d80b083 ]]
[[ "$(git hash-object "$root/HairerCriticalBath.lean")" == 5d49ece8c9f820a1b4d31d64a41c350d0eb44354 ]]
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
cp -- "$upstream/HairerBreather.lean" "$root/HairerCriticalBath.lean" "$root/VerifyHairerCriticalBath.lean" "$out/"
cd -- "$out"
export LEAN_PATH="$out:$(IFS=:; echo "${libs[*]}")"
"$lean" -j1 -s65536 -o HairerBreather.olean HairerBreather.lean
"$lean" -j1 -s65536 -o HairerCriticalBath.olean HairerCriticalBath.lean
"$lean" -j1 -s65536 VerifyHairerCriticalBath.lean | tee audit.log
LC_ALL=C tr '\n' ' ' < audit.log | LC_ALL=C tr -s ' ' > audit.flat
for thm in actual_critical_bath_breather_limit_S1 critical_bath_nearness_parity phase_average_at_quarter_pi derivative_symmetries_of_angular_branch; do
  expected="'HairerCriticalBath.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]"
  grep -Fq "$expected" audit.flat
  printf '%s\n' "$expected"
done
