#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]] || { echo "Usage: $0 /path/to/.lake/packages" >&2; exit 2; }
root="$(cd -- "$(dirname -- "$0")" && pwd -P)"
deps="$(cd -- "$1" && pwd -P)"
lean="${LEAN_BIN:-lean}"
lean="$(command -v -- "$lean")"
[[ "$("$lean" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ "$(git hash-object "$root/BaranJordanConverse.lean")" == b14432ff6ffdce5c6ff5834eba52c02efc458ea9 ]]
[[ "$(git hash-object "$root/VerifyBaranJordanConverse.lean")" == 92c086e2dce317dd2a932972b0d2755302053b85 ]]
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
cp -- "$root/BaranJordanConverse.lean" "$root/VerifyBaranJordanConverse.lean" "$out/"
cd -- "$out"
export LEAN_PATH="$out:$(IFS=:; echo "${libs[*]}")"
"$lean" -j1 -s65536 -o BaranJordanConverse.olean BaranJordanConverse.lean
"$lean" -j1 -s65536 VerifyBaranJordanConverse.lean | tee audit.log
for thm in jordan_converse_Eq2 all_measurements_optimal_Eq2; do
  grep -Fx "'BaranJordan.JordanData.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
done
