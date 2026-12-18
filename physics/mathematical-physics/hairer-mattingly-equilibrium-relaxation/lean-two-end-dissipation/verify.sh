#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]] || { echo "Usage: $0 /path/to/.lake/packages" >&2; exit 2; }
root="$(cd -- "$(dirname -- "$0")" && pwd -P)"
deps="$(cd -- "$1" && pwd -P)"
lean="${LEAN_BIN:-lean}"
lean="$(command -v -- "$lean")"
[[ "$("$lean" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
upstream="${HAIRER_BREATHER_DIR:-$root/../lean-finite-breather-tails}"
tangent="${HAIRER_TANGENT_DIR:-$root/../lean-breather-tangent}"
[[ "$(git hash-object "$upstream/HairerBreather.lean")" == b3be62b6e6bbc0f0f73ab12bccb3f80146968ded ]]
[[ "$(git hash-object "$root/VerifyHairerObserve.lean")" == d2addc52a638d29605717dfa4eadb28b54274dca ]]
[[ "$(git hash-object "$root/DEPENDENCIES.txt")" == df3dfaa18f405d7b364b2d17c539a51f9c5c57b8 ]]
[[ "$(git hash-object "$root/lean-toolchain")" == c00a53503cc3cc776c290056ed21ce7e5d80b083 ]]
[[ "$(git hash-object "$tangent/HairerBreatherParam.lean")" == 513c4214fceec5656f2f8dde8a856b65c253417e ]]
[[ "$(git hash-object "$root/HairerObserve.lean")" == 67f11e0727f759c9c594b43f13b6e527e3e17baf ]]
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
cp -- "$upstream/HairerBreather.lean" "$tangent/HairerBreatherParam.lean" "$root/HairerObserve.lean" "$root/VerifyHairerObserve.lean" "$out/"
cd -- "$out"
export LEAN_PATH="$out:$(IFS=:; echo "${libs[*]}")"
"$lean" -j1 -s65536 -o HairerBreather.olean HairerBreather.lean
"$lean" -j1 -s65536 -o HairerBreatherParam.olean HairerBreatherParam.lean
"$lean" -j1 -s65536 -o HairerObserve.olean HairerObserve.lean
"$lean" -j1 -s65536 VerifyHairerObserve.lean | tee audit.log
LC_ALL=C tr '\n' ' ' < audit.log | LC_ALL=C tr -s ' ' > audit.flat
for thm in derive_actual_weighted_eq6 uniform_two_end_observability_eq7 exact_scaled_energy_identity actual_hairer_mattingly_two_end_dissipation; do
  expected="'HairerObserve.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]"
  grep -Fq "$expected" audit.flat
  printf '%s\n' "$expected"
done
