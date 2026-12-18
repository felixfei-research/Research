#!/usr/bin/env bash
set -euo pipefail
root=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
: "${LEAN_PACKAGES:?Set LEAN_PACKAGES to the prepared exact Lean 4.24.0 dependencies}"
: "${PUBLIC_RESEARCH_CHECKOUT:?Set PUBLIC_RESEARCH_CHECKOUT to a Git clone with the exact public revision}"
lean=${LEAN:-lean}
compiler=797c613eb9b6d4ec95db23e3e00af9ac6657f24b
base=38145e4087161a01ebdcbdd29c954de774d95c68
[[ "$("$lean" --githash)" == "$compiler" ]]
git -C "$PUBLIC_RESEARCH_CHECKOUT" cat-file -e "$base^{commit}"
work=$(mktemp -d "${TMPDIR:-/tmp}/fa1f-dense-check.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir "$work/sources" "$work/output"
paths=
check_deps() {
  while IFS=$'\t' read -r name hash; do
    dir="$LEAN_PACKAGES/$name"
    [[ "$(git -C "$dir" rev-parse HEAD)" == "$hash" ]]
    [[ -z "$(git -C "$dir" status --porcelain --untracked-files=no)" ]]
    [[ -d "$dir/.lake/build/lib/lean" ]]
  done < "$root/DENSE-DEPENDENCIES.tsv"
}
check_deps
while IFS=$'\t' read -r name hash; do
  paths="$paths:$LEAN_PACKAGES/$name/.lake/build/lib/lean"
done < "$root/DENSE-DEPENDENCIES.tsv"
while IFS=$'\t' read -r kind hash rel; do
  name=${rel##*/}
  [[ ! -e "$work/sources/$name" ]]
  case "$kind" in
    provider) git -C "$PUBLIC_RESEARCH_CHECKOUT" show "$base:$rel" > "$work/sources/$name" ;;
    dense) cp "$root/$rel" "$work/sources/$name" ;;
    *) exit 1 ;;
  esac
  [[ "$(git hash-object "$work/sources/$name")" == "$hash" ]]
done < "$root/DENSE-REPLAY-MANIFEST.tsv"
export LEAN_PATH="$work/output$paths"
cd "$work/sources"
while IFS=$'\t' read -r kind hash rel; do
  name=${rel##*/}
  "$lean" -j 1 -o "$work/output/${name%.lean}.olean" "$name" > "$work/$name.log" 2>&1 || {
    cat "$work/$name.log"; exit 1;
  }
done < "$root/DENSE-REPLAY-MANIFEST.tsv"
audit="$work/VerifyDenseSeeds.lean.log"
cat "$audit"
for id in actual_line_right_front_intertwining actual_line_one_vacancy_to_dense_seed; do
  grep -Fx "'FA1FLine.$id' depends on axioms: [propext, Classical.choice, Quot.sound]" "$audit"
done
! grep -q 'sorryAx' "$audit"
check_deps
[[ "$("$lean" --githash)" == "$compiler" ]]
