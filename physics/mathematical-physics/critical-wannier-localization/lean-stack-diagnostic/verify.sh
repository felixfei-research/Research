#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]] || { echo "Usage: $0 /path/to/.lake/packages" >&2; exit 2; }
root="$(cd -- "$(dirname -- "$0")" && pwd -P)"
deps="$(cd -- "$1" && pwd -P)"
tiles="$(cd -- "${WANNIER_TILES_DIR:-$root/../lean}" && pwd -P)"
[[ "$(git hash-object "$tiles/WannierTiles.lean")" == aadb27dda8338d1f5b9a9bddbaf230c943ce13c8 ]]
lean="${LEAN_BIN:-lean}"
lean="$(command -v -- "$lean")"
[[ "$("$lean" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ "$(git hash-object "$root/WannierStackDiagnostics.lean")" == 9baff590f293804ac8820c9f68b17cbd1e76c4e5 ]]
[[ "$(git hash-object "$root/VerifyWannierStacks.lean")" == 5ce8820e9b565e59fa4dbed2b58b06b5b1529603 ]]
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
cp -- "$root/WannierStackDiagnostics.lean" "$root/VerifyWannierStacks.lean" "$out/"
cp -- "$tiles/WannierTiles.lean" "$out/"
cd -- "$out"
export LEAN_PATH="$out:$(IFS=:; echo "${libs[*]}")"
"$lean" -j1 -s65536 -o WannierTiles.olean WannierTiles.lean
"$lean" -j1 -s65536 -o WannierStackDiagnostics.olean WannierStackDiagnostics.lean
"$lean" -j1 -s65536 VerifyWannierStacks.lean | tee audit.log
LC_ALL=C tr '\n' ' ' < audit.log | LC_ALL=C tr -s ' ' > audit.flat
for thm in substitution_uniform_mean every_substitution_block_hit substitution_no_zero_density_deletion sparse_uniform_mean sparse_deletion_preserves_constant sparse_unbounded_height section82_two_stack_diagnostic; do
  expected="'WannierStackDiagnostics.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]"
  grep -Fq "$expected" audit.flat
  printf '%s\n' "$expected"
done
