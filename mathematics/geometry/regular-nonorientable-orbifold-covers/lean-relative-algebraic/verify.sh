#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]] || { echo "Usage: $0 /path/to/.lake/packages" >&2; exit 2; }
root="$(cd -- "$(dirname -- "$0")" && pwd -P)"
deps="$(cd -- "$1" && pwd -P)"
lower="$(cd -- "${ORBIFOLD_LOWER_DIR:-$root/../lean-alternating-epimorphisms}" && pwd -P)"
bad="$(cd -- "${ORBIFOLD_BAD_DIR:-$root/../lean-bad-epimorphism-proportion}" && pwd -P)"
core="$(cd -- "${ORBIFOLD_CORE_DIR:-$root/../lean-core-full-normalizer}" && pwd -P)"
[[ "$(git hash-object "$lower/OrbifoldAlternating.lean")" == d6be871d7e0b25f5523fbfedbf1bf07d90f4415d ]]
[[ "$(git hash-object "$bad/OrbifoldBad.lean")" == 847417dc35d08bb9d6029c7ca707350fd5f94399 ]]
[[ "$(git hash-object "$core/OrbifoldCore.lean")" == 335ed9331004c7908092b983aadad944ce594c72 ]]
lean="${LEAN_BIN:-lean}"
lean="$(command -v -- "$lean")"
[[ "$("$lean" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ "$(git hash-object "$root/OrbifoldRelative.lean")" == 2bcaee09b078b79a596ce9d7702d2f3cab8ef534 ]]
[[ "$(git hash-object "$root/VerifyOrbifoldRelative.lean")" == 77b23ff92036c90aa439764e6d0eecc6d2fa4cb7 ]]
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
cp -- "$root/OrbifoldRelative.lean" "$root/VerifyOrbifoldRelative.lean" "$out/"
cp -- "$lower/OrbifoldAlternating.lean" "$bad/OrbifoldBad.lean" "$core/OrbifoldCore.lean" "$out/"
cd -- "$out"
export LEAN_PATH="$out:$(IFS=:; echo "${libs[*]}")"
"$lean" -j1 -s65536 -o OrbifoldAlternating.olean OrbifoldAlternating.lean
"$lean" -j1 -s65536 -o OrbifoldBad.olean OrbifoldBad.lean
"$lean" -j1 -s65536 -o OrbifoldCore.olean OrbifoldCore.lean
"$lean" -j1 -s65536 -o OrbifoldRelative.olean OrbifoldRelative.lean
"$lean" -j1 -s65536 VerifyOrbifoldRelative.lean | tee audit.log
LC_ALL=C tr '\n' ' ' < audit.log | LC_ALL=C tr -s ' ' > audit.flat
for thm in exact_mod_five_index chosenB_normalizer chosenB_orientation eventually_good_surface_epimorphisms relative_all_large_alt_cores actual_relative_group_theorem actual_relative_after_modfive_enlargement; do
  expected="'OrbifoldRelative.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]"
  grep -Fq "$expected" audit.flat
  printf '%s\n' "$expected"
done
