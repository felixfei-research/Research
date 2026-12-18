#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
packages="$(cd "${1:?supply prepared .lake/packages}" && pwd)"
[[ "$(lean --short-version)" == 4.24.0 ]]
[[ "$(lean --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
python3 - "$packages" <<'PY'
import json, pathlib, subprocess, sys
base=pathlib.Path(sys.argv[1])
for pkg in json.load(open('lake-manifest.json'))['packages']:
 p=base/pkg['name']
 assert subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()==pkg['rev'],p
PY
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
out="$(mktemp -d "${TMPDIR:-/tmp}/noac-replay.XXXXXX")"
provider="$(cd "$(dirname "${2:?supply public GWHighEnergy.lean}")" && pwd)/$(basename "$2")"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$(find -L "$packages" -type d -path '*/build/lib/lean' -print | paste -sd: -)"
[[ "$(git hash-object "$provider")" == 3428ddf1b5677a781d39740dcf53c4104f027513 ]]
cp "$provider" "$out/GWHighEnergy.lean"
(cd "$out"; lean -j1 -s65536 -o GWHighEnergy.olean GWHighEnergy.lean) | tee "$out/GWHighEnergy.log"
while IFS= read -r module; do
  cp "$src/$module.lean" "$out/$module.lean"
  (cd "$out"; lean -j1 -s65536 -o "$module.olean" "$module.lean") | tee "$out/$module.log"
done <ModuleOrder.txt
grep -F "'GWNoAC.no_ac_from_poisson_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/GWNoACFull.log"
grep -F "'GWNoAC.probability_cavity_real_near_critical' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/GWNoACMain.log"
grep -F "'GWNoAC.transfer_diagonal_ac' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/GWNoACSpectral.log"
grep -F "'GWNoAC.actual_high_energy_gap' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/GWNoACHighEndpoint.log"
grep -F "'GWNoAC.no_ac_with_actual_high_energy' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/GWNoACIntegrated.log"

if grep -q "sorryAx" "$out"/*.log; then exit 1; fi
