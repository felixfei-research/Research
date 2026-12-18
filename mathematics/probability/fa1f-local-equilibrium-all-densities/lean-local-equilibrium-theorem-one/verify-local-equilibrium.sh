#!/usr/bin/env bash
set -euo pipefail
root=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
: "${LEAN_PACKAGES:?Set LEAN_PACKAGES to the prepared exact Lean 4.24.0 dependencies}"
: "${PUBLIC_RESEARCH_CHECKOUT:?Set PUBLIC_RESEARCH_CHECKOUT to a Git clone with the exact public revision}"
lean=${LEAN:-lean}
compiler=797c613eb9b6d4ec95db23e3e00af9ac6657f24b
base=b4a2905432e15f7e84b44091cb8035d53316a384
dep_table=mathematics/probability/fa1f-local-equilibrium-all-densities/lean-line-vacancy-estimate/DENSE-DEPENDENCIES.tsv
dep_hash=fa1433a3f21020815f55b0ed61fa6359742cddaf
[[ "$("$lean" --githash)" == "$compiler" ]]
git -C "$PUBLIC_RESEARCH_CHECKOUT" cat-file -e "$base^{commit}"
work=$(mktemp -d "${TMPDIR:-/tmp}/fa1f-local-equilibrium.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir "$work/sources" "$work/output"
git -C "$PUBLIC_RESEARCH_CHECKOUT" show "$base:$dep_table" > "$work/deps.tsv"
[[ "$(git -C "$PUBLIC_RESEARCH_CHECKOUT" ls-tree "$base" -- "$dep_table" | cut -d' ' -f1)" == 100644 ]]
[[ "$(git hash-object "$work/deps.tsv")" == "$dep_hash" ]]
[[ "$(shasum -a 256 "$root/LOCAL-EQUILIBRIUM-MANIFEST.tsv" | awk '{print $1}')" == e012ab71d81e259c0d12a0dcc8bc8b7548051f685f11ec7a82f567c2e6f8b665 ]]
[[ "$(awk -F '\t' '$1=="provider" {n++} END {print n}' "$root/LOCAL-EQUILIBRIUM-MANIFEST.tsv")" == 197 ]]
[[ "$(awk -F '\t' '$1=="local" {n++} END {print n}' "$root/LOCAL-EQUILIBRIUM-MANIFEST.tsv")" == 30 ]]
paths=
check_deps() {
  while IFS=$'\t' read -r name hash; do
    dir="$LEAN_PACKAGES/$name"
    [[ "$(git -C "$dir" rev-parse HEAD)" == "$hash" ]]
    [[ -z "$(git -C "$dir" status --porcelain --untracked-files=no)" ]]
    [[ -d "$dir/.lake/build/lib/lean" ]]
  done < "$work/deps.tsv"
}
check_deps
while IFS=$'\t' read -r name hash; do
  paths="$paths:$LEAN_PACKAGES/$name/.lake/build/lib/lean"
done < "$work/deps.tsv"
while IFS=$'\t' read -r kind hash rel; do
  name=${rel##*/}
  [[ ! -e "$work/sources/$name" ]]
  case "$kind" in
    provider)
      [[ "$(git -C "$PUBLIC_RESEARCH_CHECKOUT" ls-tree "$base" -- "$rel" | cut -d' ' -f1)" == 100644 ]]
      git -C "$PUBLIC_RESEARCH_CHECKOUT" show "$base:$rel" > "$work/sources/$name" ;;
    local) [[ "$rel" == "$name" && -f "$root/$name" && ! -L "$root/$name" && ! -x "$root/$name" ]]
      cp "$root/$name" "$work/sources/$name" ;;
    *) exit 1 ;;
  esac
  [[ "$(git hash-object "$work/sources/$name")" == "$hash" ]]
done < "$root/LOCAL-EQUILIBRIUM-MANIFEST.tsv"
export LEAN_PATH="$work/output$paths"
cd "$work/sources"
while IFS=$'\t' read -r kind hash rel; do
  name=${rel##*/}
  "$lean" -j 1 -o "$work/output/${name%.lean}.olean" "$name" > "$work/$name.log" 2>&1 || {
    cat "$work/$name.log"; exit 1;
  }
done < "$root/LOCAL-EQUILIBRIUM-MANIFEST.tsv"
det="$work/VerifyFA1FLocalEquilibrium.lean.log"
rnd="$work/VerifyFA1FRandomInitial.lean.log"
cat "$det" "$rnd"
[[ "$(grep -c 'depends on axioms:' "$det")" == 3 ]]
[[ "$(grep -c 'depends on axioms:' "$rnd")" == 4 ]]
grep -Fx "'FA1FLine.actual_FA1f_local_equilibrium_all_densities' depends on axioms: [propext, Classical.choice, Quot.sound]" "$det"
grep -Fx "'FA1FLine.actual_ring_clipped_exponential_mixing_profile' depends on axioms: [propext, Classical.choice, Quot.sound]" "$det"
grep -Fx "'FA1FLine.actual_line_final_good_state_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]" "$det"
grep -Fx "'FA1FLine.actual_initial_tail_is_probability' depends on axioms: [propext, Classical.choice, Quot.sound]" "$rnd"
grep -Fx "'FA1FLine.actual_FA1f_initial_law_error' depends on axioms: [propext, Classical.choice, Quot.sound]" "$rnd"
grep -Fx "'FA1FLine.actual_FA1f_initial_law_local_convergence' depends on axioms: [propext, Classical.choice, Quot.sound]" "$rnd"
grep -Fx "'FA1FLine.actual_FA1f_initial_law_exponential' depends on axioms: [propext, Classical.choice, Quot.sound]" "$rnd"
if grep -q 'sorryAx' "$det" "$rnd"; then exit 1; fi
check_deps
[[ "$("$lean" --githash)" == "$compiler" ]]
