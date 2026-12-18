#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=${1:?usage: verify.sh BranchingAngular.lean PREPARED_LAKE_DIRECTORY}
cache=${2:?supply a prepared project with the pinned package builds}
cache=$(cd "$cache" && pwd)
[[ $(lean --short-version) == 4.24.0 ]]
[[ $(lean --githash) == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ $(git hash-object "$base") == f5cacbcc4e5abc5682a51f4058cedb8a1523d828 ]]
python3 - "$cache" <<'PY'
import json,subprocess,sys
from pathlib import Path
p=Path(sys.argv[1])/'.lake/packages'
for d in json.load(open('lake-manifest.json'))['packages']:
 g=p/d['name']
 assert subprocess.check_output(['git','-C',str(g),'rev-parse','HEAD'],text=True).strip()==d['rev'],g
PY
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$base" "$tmp/BranchingAngular.lean"
export LEAN_PATH="$tmp:$(find -L "$cache/.lake/packages" -type d -path '*/build/lib/lean' -print | paste -sd: -)"
cp ./*.lean "$tmp"
while read -r m; do
  (cd "$tmp"; lean -j1 -s65536 -o "$m.olean" "$m.lean") | tee "$tmp/$m.log"
  ! grep -Eq 'sorryAx|declaration uses .sorry.' "$tmp/$m.log"
done < <(printf '%s\n' BranchingAngular; cat ModuleOrder.txt)
grep -Fq "'BranchingAngular.selected_domination' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/BranchingAngular.log"
for th in RestartDerivativeAt.dominates SelectedCrossing.dominates divergent_critical_angular_integral bbm_divergent_critical_test_all_open; do
  grep -Fq "'BBMAngular.$th' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/BBMAngularDivergentTheorem.log"
done
