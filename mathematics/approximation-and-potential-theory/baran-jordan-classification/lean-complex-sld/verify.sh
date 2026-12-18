#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]] || { echo "Usage: $0 /path/to/.lake/packages" >&2; exit 2; }
root="$(cd -- "$(dirname -- "$0")" && pwd -P)"
deps="$(cd -- "$1" && pwd -P)"
lean="${LEAN_BIN:-lean}"
lean="$(command -v -- "$lean")"
[[ "$("$lean" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ "$(git hash-object "$root/BaranMatrixSLD.lean")" == eb9435a1539c01b64decf6874eb850203ca51260 ]]
[[ "$(git hash-object "$root/VerifyBaranMatrixSLD.lean")" == b7290ab71719ff2c19b623ea29ef9291a2212a53 ]]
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
cp -- "$root/BaranMatrixSLD.lean" "$root/VerifyBaranMatrixSLD.lean" "$out/"
cd -- "$out"
export LEAN_PATH="$out:$(IFS=:; echo "${libs[*]}")"
"$lean" -j1 -s65536 -o BaranMatrixSLD.olean BaranMatrixSLD.lean
"$lean" -j1 -s65536 VerifyBaranMatrixSLD.lean | tee audit.log
for thm in matrix_Baran_Eq2; do
  grep -Fx "'MatrixBaran.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
done
