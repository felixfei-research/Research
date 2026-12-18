#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=${1:?usage: verify.sh PUBLIC_ARTICLE_DIRECTORY PREPARED_LAKE_DIRECTORY}
cache=${2:?supply a prepared Lean 4.24.0 Mathlib project}
base=$(cd "$base" && pwd)
cache=$(cd "$cache" && pwd)
[[ $(lean --short-version) == 4.24.0 ]]
[[ $(lean --githash) == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ $(git -C "$cache/.lake/packages/mathlib" rev-parse HEAD) == f897ebcf72cd16f89ab4577d0c826cd14afaafc7 ]]
python3 - "$cache" <<'PY'
import json,subprocess,sys
from pathlib import Path
p=Path(sys.argv[1])/'.lake/packages'
for d in json.load(open('lake-manifest.json'))['packages']:
 g=p/d['name']
 assert subprocess.check_output(['git','-C',str(g),'rev-parse','HEAD'],text=True).strip()==d['rev'],g
PY
while IFS=$'\t' read -r sha file; do
  [[ "$sha" == "$(git hash-object "$base/$file")" ]]
done < OfficialDeps.tsv
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:$(find -L "$cache/.lake/packages" -type d -path '*/build/lib/lean' -print | paste -sd: -)"
while read -r f; do
  src="$base/$f"
  if [[ "$f" = ./* ]]; then src="$PWD/$f"; fi
  m=$(basename "$f" .lean)
  cp "$src" "$tmp/$m.lean"
  (cd "$tmp"; lean -j1 -s65536 -o "$m.olean" "$m.lean") | tee "$tmp/$m.log"
  ! grep -Eq 'sorryAx|declaration uses .sorry.' "$tmp/$m.log"
done < ModuleOrder.txt
grep -Fq "'GWCover.actual_gw_annealed_cover_return_moments' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/GWCoverMomentTheorem.log"
for endpoint in scaledCoupling_second actual_clock_scaled_squared_difference_tends_zero actual_clock_transfer actual_gw_annealed_both_clocks_same_limit; do
  grep -Fq "'GWCover.$endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/GWClockFullTheorem.log"
done
