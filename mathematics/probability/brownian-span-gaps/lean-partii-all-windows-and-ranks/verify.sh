#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?set exact Lean executable}" "${MATHLIB_PACKAGES:?set prepared locked dependencies}" "${SPAN_SOURCES:?set colon-separated exact public module source directories}" "${SPAN_OLEANS:?set colon-separated prepared public module output directories}"
test "$("$LEAN_BIN" --short-version)" = 4.24.0
test "$("$LEAN_BIN" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
shasum -a 256 -c SHA256SUMS
python3 - "$MATHLIB_PACKAGES" <<'PY'
import json,pathlib,subprocess,sys
root=pathlib.Path(sys.argv[1])
for pkg in json.load(open('lake-manifest.json'))['packages']:
    if pkg.get('type')=='git':
        path=root/pkg['name']
        assert subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True).strip()==pkg['rev'],path
PY
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
IFS=: read -r -a src <<< "$SPAN_SOURCES"
IFS=: read -r -a obj <<< "$SPAN_OLEANS"
while IFS=$'\t' read -r module commit blob path; do
  match=
  for dir in "${src[@]}"; do
    if [ -f "$dir/$module.lean" ] && [ "$(git hash-object "$dir/$module.lean")" = "$blob" ]; then match="$dir/$module.lean"; break; fi
  done
  test -n "$match"
  case "$module" in
    SpanAERampLaw|SpanGlobalProbability) cp "$match" "$tmp/$module.lean" ;;
    *) found=0; for dir in "${obj[@]}"; do test ! -r "$dir/$module.olean" || found=1; done
       test "$found" = 1 ;;
  esac
done < Providers.tsv
cp SpanPartIIJoin.lean "$tmp/"
export LEAN_PATH="$tmp:$SPAN_OLEANS:$(find -L "$MATHLIB_PACKAGES" -type d -path '*/build/lib/lean' | paste -sd: -)"
for m in SpanAERampLaw SpanGlobalProbability SpanPartIIJoin; do
  (cd "$tmp" && "$LEAN_BIN" -j1 -D Elab.async=false -o "$m.olean" "$m.lean") 2>&1 | tee "$tmp/$m.log"
  if grep -Eq 'sorryAx|uses .sorry.' "$tmp/$m.log"; then exit 1; fi
done
python3 - "$tmp/SpanPartIIJoin.log" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
a=dict(re.findall(r"'BrownianSpanGlobal\.([^']+)' depends on axioms: \[([^]]*)\]",s))
assert set(a)=={"partII_actual_all_windows_and_ranks","phase_closed_count_eq","boxCount_tendsto"},a
for name, axioms in a.items():
    assert set(re.split(r",\s*",axioms)) <= {"propext","Classical.choice","Quot.sound"}, (name,axioms)
PY
