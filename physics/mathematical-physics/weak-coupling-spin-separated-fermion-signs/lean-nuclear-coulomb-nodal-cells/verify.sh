#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
packages="$(cd "${1:?Usage: ./verify.sh /path/to/.lake/packages}" && pwd)"
lean_bin="${LEAN_BIN:-lean}"
[[ "$("$lean_bin" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ "$(git -C "$packages/mathlib" rev-parse HEAD)" == f897ebcf72cd16f89ab4577d0c826cd14afaafc7 ]]
python3 - "$packages" "$src/lake-manifest.json" <<'PY'
import json
import pathlib
import subprocess
import sys
root = pathlib.Path(sys.argv[1])
for p in json.load(open(sys.argv[2]))['packages']:
    path = root / p['name']
    if p['name'] == 'Cli' and not path.exists():
        continue
    rev = subprocess.check_output(['git', '-C', str(path), 'rev-parse', 'HEAD'], text=True).strip()
    assert rev == p['rev'], (path, rev, p['rev'])
PY
if command -v sha256sum >/dev/null 2>&1; then sha256sum --quiet -c SHA256SUMS; else shasum -a 256 -s -c SHA256SUMS; fi
paths=()
for p in "$packages"/*; do
    lib="$p/.lake/build/lib/lean"
    if [ -d "$lib" ]; then paths+=("$lib"); fi
done
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
resolved="$(IFS=:; echo "${paths[*]}")"
export LEAN_PATH="$build:$resolved"
while read -r module; do
    cp "$src/$module.lean" "$build/"
    (cd "$build"; "$lean_bin" -j1 -s65536 -o "$module.olean" "$module.lean")
done < MODULES.txt
cp VerifyQMCNuclear.lean "$build/"
(cd "$build"; "$lean_bin" -j1 -s65536 VerifyQMCNuclear.lean) | tee "$build/verify.log"
while read -r theorem; do
    grep -Fq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/verify.log"
done <<'THEOREMS'
QMC.actual_double_well_heat_profiles
QMC.actual_coulomb_pair_strict
QMCFinite.reduced_mirror_negative
QMCFinite.block_paths_of_cut
QMCFinite.nuclear_two_centre_exact_four_then_two
THEOREMS
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$build/verify.log"
