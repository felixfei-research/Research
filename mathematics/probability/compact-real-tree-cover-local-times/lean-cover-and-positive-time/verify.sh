#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=${1:?usage: verify.sh GraftSeparation.lean PREPARED_LAKE_DIRECTORY}
cache=${2:?supply a prepared project with the pinned package builds}
cache=$(cd "$cache" && pwd)
[[ $(lean --short-version) == 4.24.0 ]]
[[ $(lean --githash) == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ $(git hash-object "$base") == 33a6d88715504617d030b20639d28cf97f071105 ]]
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
cp "$base" "$tmp/GraftSeparation.lean"
export LEAN_PATH="$tmp:$(find -L "$cache/.lake/packages" -type d -path '*/build/lib/lean' -print | paste -sd: -)"
cp ./*.lean "$tmp"
while read -r m; do
  (cd "$tmp"; lean -j1 -s65536 -o "$m.olean" "$m.lean") | tee "$tmp/$m.log"
  ! grep -Eq 'sorryAx|declaration uses .sorry.' "$tmp/$m.log"
done < <(printf '%s\n' GraftSeparation; cat ModuleOrder.txt)
grep -Fq "'GraftSeparation.zero_strictly_before' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/GraftSeparation.log"
while read -r mod decl; do
  grep -Fq "'CompactTreeLocalTimes.$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/$mod.log"
done <<'AUDIT'
CompactTreeExcursion positive_stopped_label_atomless
CompactTreeSkeleton a_s_skeleton_dichotomy
CompactTreeRayKnight ray_knight_uniform_growth
CompactTreeCoverBridge cover_time_from_shifted_dichotomy
CompactTreeCoverTheorem actual_cover_equals_positive_time
AUDIT
