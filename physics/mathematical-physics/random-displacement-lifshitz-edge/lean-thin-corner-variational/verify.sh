#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]] || { echo "Usage: $0 /path/to/.lake/packages" >&2; exit 2; }
root="$(cd -- "$(dirname -- "$0")" && pwd -P)"
deps="$(cd -- "$1" && pwd -P)"
lean="${LEAN_BIN:-lean}"
lean="$(command -v -- "$lean")"
[[ "$("$lean" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ "$(git hash-object "$root/ThinCornerVariational.lean")" == c84c44c2a03344302ec57256a2922f4e1321379a ]]
[[ "$(git hash-object "$root/VerifyThinCornerVariational.lean")" == 6c770ef8b3004430184749d0edca2ff50c4142e5 ]]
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
cp -- "$root/ThinCornerVariational.lean" "$root/VerifyThinCornerVariational.lean" "$out/"
cd -- "$out"
export LEAN_PATH="$out:$(IFS=:; echo "${libs[*]}")"
"$lean" -j1 -s65536 -o ThinCornerVariational.olean ThinCornerVariational.lean
"$lean" -j1 -s65536 VerifyThinCornerVariational.lean | tee audit.log
LC_ALL=C tr '\n' ' ' < audit.log | LC_ALL=C tr -s ' ' > audit.flat
for thm in actual_smooth_core_variational_rate actual_smooth_core_anisotropy physical_smooth_core_eq4 actual_positive_definite_smooth_core_eq4; do
  expected="'LifshitzVariational.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]"
  grep -Fq "$expected" audit.flat
  printf '%s\n' "$expected"
done
