#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?set exact Lean executable}" "${MATHLIB_PACKAGES:?set prepared locked dependencies}" "${ZWART_SOURCES:?set colon-separated exact public source directories}" "${ZWART_OLEANS:?set colon-separated matching prepared module output directories}"
test "$("$LEAN_BIN" --short-version)" = 4.24.0
test "$("$LEAN_BIN" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
shasum -a 256 -c SHA256SUMS
python3 - "$MATHLIB_PACKAGES" <<'PY'
import json,pathlib,subprocess,sys
root=pathlib.Path(sys.argv[1])
for pkg in json.load(open('lake-manifest.json'))['packages']:
    if pkg.get('type') != 'git': continue
    dst=root/pkg['name']
    assert subprocess.check_output(['git','-C',str(dst),'rev-parse','HEAD'],text=True).strip()==pkg['rev'],dst
PY
IFS=: read -r -a src <<< "$ZWART_SOURCES"
IFS=: read -r -a obj <<< "$ZWART_OLEANS"
while IFS=$'\t' read -r module commit blob path; do
  match=0
  for dir in "${src[@]}"; do
    if [ -f "$dir/$module.lean" ] && [ "$(git hash-object "$dir/$module.lean")" = "$blob" ]; then match=1; fi
  done
  test "$match" = 1
  count=0
  for dir in "${obj[@]}"; do
    if [ -r "$dir/$module.olean" ]; then count=$((count+1)); fi
  done
  test "$count" = 1
done < Providers.tsv
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:$ZWART_OLEANS:$(find -L "$MATHLIB_PACKAGES" -type d -path '*/build/lib/lean' | paste -sd: -)"
while read -r m; do
  "$LEAN_BIN" -j1 -D Elab.async=false -o "$tmp/$m.olean" "$m.lean" 2>&1 | tee "$tmp/$m.log"
  if grep -Eq 'sorryAx|uses .sorry.' "$tmp/$m.log"; then exit 1; fi
done < BuildPlan.txt
python3 - "$tmp/ZwartOriginalJoin.log" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
a=dict(re.findall(r"'ZwartEmpty\.([^']+)' depends on axioms: \[([^]]*)\]",s))
assert set(a)=={"zwart_compact_horizon_original_join","joined_stationary_SSC","stationaryResidual_probability","stationaryResidual_firstMoment"},a
for name, axioms in a.items():
    assert set(re.split(r",\s*",axioms)) <= {"propext","Classical.choice","Quot.sound"}, (name,axioms)
PY
