#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]] || { echo "Usage: $0 /path/to/.lake/packages" >&2; exit 2; }
root="$(cd -- "$(dirname -- "$0")" && pwd -P)"
deps="$(cd -- "$1" && pwd -P)"
lean="${LEAN_BIN:-lean}"
lean="$(command -v -- "$lean")"
[[ "$("$lean" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ "$(git hash-object "$root/BaranFisher.lean")" == 4ae0373180e2ed1f5bc4e9ae853af382524b7632 ]]
[[ "$(git hash-object "$root/VerifyBaranFisher.lean")" == 7052b91211ade148f121295920911705b6652e9c ]]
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
cp -- "$root/BaranFisher.lean" "$root/VerifyBaranFisher.lean" "$out/"
cd -- "$out"
export LEAN_PATH="$out:$(IFS=:; echo "${libs[*]}")"
"$lean" -j1 -s65536 -o BaranFisher.olean BaranFisher.lean
"$lean" -j1 -s65536 VerifyBaranFisher.lean | tee audit.log
for thm in Fisher_supremum_eq_baran_with_angular_BLMR Fisher_maximum_eq_baran_with_angular_BLMR; do
  grep -Fx "'BaranFisher.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
done
