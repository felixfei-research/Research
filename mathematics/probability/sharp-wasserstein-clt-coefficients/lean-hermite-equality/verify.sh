#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]] || { echo "Usage: $0 /path/to/.lake/packages" >&2; exit 2; }
root="$(cd -- "$(dirname -- "$0")" && pwd -P)"
deps="$(cd -- "$1" && pwd -P)"
lean="$(command -v -- "${LEAN_BIN:-lean}")"
[[ "$("$lean" --short-version)" == 4.24.0 ]]
[[ "$("$lean" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
while read -r hash path; do
  [[ "$(git hash-object "$root/$path")" == "$hash" ]]
done < "$root/source-git-blobs.txt"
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
cd -- "$root"
while read -r m; do
  "$lean" -j1 -s65536 -o "$out/$m.olean" "$m.lean" > "$out/$m.log" 2>&1 ||
    { cat "$out/$m.log"; exit 1; }
done < build-order.txt
cat "$out/VerifyWassersteinHermite.log"
tr '\n' ' ' < "$out/VerifyWassersteinHermite.log" | tr -s ' ' > "$out/audit-flat.log"
for thm in standardGaussianMeasure_probability CubicTensor.Wasserstein_PartII_Hermite_equality \
  CubicTensor.hermite_actual_distributional_source CubicTensor.gaussian_optimizer_classification \
  CubicTensor.standard_gaussian_original_optimal_iff; do
  grep -Fq "'WassersteinHermite.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/audit-flat.log"
done
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$out/VerifyWassersteinHermite.log"
