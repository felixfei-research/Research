#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?set exact Lean executable}" "${MATHLIB_PACKAGES:?set prepared locked dependencies}"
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
cp WannierSparseCut.lean "$tmp/"
export LEAN_PATH="$tmp:$(find -L "$MATHLIB_PACKAGES" -type d -path '*/build/lib/lean' | paste -sd: -)"
(cd "$tmp" && "$LEAN_BIN" -j1 -D Elab.async=false -o WannierSparseCut.olean WannierSparseCut.lean) 2>&1 | tee "$tmp/build.log"
python3 - "$tmp/build.log" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
a=dict(re.findall(r"'WannierSparseCut\.([^']+)' depends on axioms: \[([^]]*)\]",s))
assert set(a)=={"sparse_cut_iff_directional_correction","invariant_support_coboundary_iff_sparse_cut","continuousInt_extends_closed","finiteInt_extends_stoneCech","stoneCech_H13_iff_sparse_cut"},a
assert 'sorryAx' not in s and "uses 'sorry'" not in s
for name, axioms in a.items():
    assert set(re.split(r",\s*",axioms)) <= {"propext","Classical.choice","Quot.sound"}, (name,axioms)
PY
