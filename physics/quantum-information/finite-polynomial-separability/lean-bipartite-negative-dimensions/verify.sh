#!/usr/bin/env bash
set -euo pipefail
[[ $# == 2 ]] || { echo "Usage: $0 /path/to/.lake/packages /path/to/lean-bipartite-obstruction" >&2; exit 2; }
root="$(cd -- "$(dirname -- "$0")" && pwd -P)"
deps="$(cd -- "$1" && pwd -P)"
base="$(cd -- "$2" && pwd -P)"
lean="$(command -v -- "${LEAN_BIN:-lean}")"
[[ "$("$lean" --short-version)" == 4.24.0 ]]
[[ "$("$lean" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
check_files() {
  local directory="$1"
  while read -r hash path; do
    [[ -f "$directory/$path" && "$(git hash-object "$directory/$path")" == "$hash" ]]
  done < "$2"
}
check_files "$base" "$root/base-source-blobs.txt"
check_files "$root" "$root/source-git-blobs.txt"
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
export LEAN_PATH="$out:$(IFS=:; echo "${libs[*]}")"
compile() {
  local dir="$1" list="$2" m
  (
    cd -- "$dir"
    while read -r m; do
      "$lean" -j1 -s65536 -o "$out/$m.olean" "$m.lean" > "$out/$m.log" 2>&1 ||
        { cat "$out/$m.log"; exit 1; }
    done < "$list"
  )
}
compile "$base" "$root/base-build-order.txt"
compile "$root" "$root/build-order.txt"
audit="$out/VerifyCDBipLarger.log"
cat "$audit"
tr '\n' ' ' < "$audit" | tr -s ' ' > "$out/audit-flat.log"
for thm in pad_density pad_sep_iff translateTests_eval bipartite_no_finite_weak_tests; do
  grep -Fq "'CDBipartite.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/audit-flat.log"
done
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$audit"
