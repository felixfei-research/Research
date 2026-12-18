#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]] || { echo "Usage: $0 /path/to/.lake/packages" >&2; exit 2; }
root="$(cd -- "$(dirname -- "$0")" && pwd -P)"
deps="$(cd -- "$1" && pwd -P)"
lower="$(cd -- "${ORBIFOLD_LOWER_DIR:-$root/../lean-alternating-epimorphisms}" && pwd -P)"
[[ "$(git hash-object "$lower/OrbifoldAlternating.lean")" == d6be871d7e0b25f5523fbfedbf1bf07d90f4415d ]]
lean="${LEAN_BIN:-lean}"
lean="$(command -v -- "$lean")"
[[ "$("$lean" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ "$(git hash-object "$root/OrbifoldBad.lean")" == 847417dc35d08bb9d6029c7ca707350fd5f94399 ]]
[[ "$(git hash-object "$root/VerifyOrbifoldBad.lean")" == a32e05646fc1c8bc423e3187a431a53b5c0f797c ]]
[[ "$(git hash-object "$root/DEPENDENCIES.txt")" == df3dfaa18f405d7b364b2d17c539a51f9c5c57b8 ]]
[[ "$(git hash-object "$root/lean-toolchain")" == c00a53503cc3cc776c290056ed21ce7e5d80b083 ]]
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
cp -- "$root/OrbifoldBad.lean" "$root/VerifyOrbifoldBad.lean" "$out/"
cp -- "$lower/OrbifoldAlternating.lean" "$out/"
cd -- "$out"
export LEAN_PATH="$out:$(IFS=:; echo "${libs[*]}")"
"$lean" -j1 -s65536 -o OrbifoldAlternating.olean OrbifoldAlternating.lean
"$lean" -j1 -s65536 -o OrbifoldBad.olean OrbifoldBad.lean
"$lean" -j1 -s65536 VerifyOrbifoldBad.lean | tee audit.log
for thm in actual_prime_torsion_upper actual_commuting_pair_upper actual_nec_hom_bound bad_has_prime_overgroup sigmaBadMap_injective fixed_nec_log_hom_bound actual_bad_epimorphism_proportion_zero; do
  grep -Fx "'OrbifoldBad.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
done
