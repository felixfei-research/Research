#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 - <<'PY'
from pathlib import Path
from hashlib import sha256
for line in Path('SHA256SUMS').read_text().splitlines():
    h,p = line.split('  ',1)
    assert sha256(Path(p).read_bytes()).hexdigest()==h, p
print('Certificate source checksums PASS')
PY
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT HUP INT TERM
export PYTHONDONTWRITEBYTECODE=1
cp stillinger-low-a-gap-verifier.py "$W/stillinger_low_a_gap_verifier.py"
export PYTHONPATH="$W"
python3 - <<'PY'
from fractions import Fraction
from runpy import run_path
r=run_path('stillinger-global-a-coarse-verifier.py')
assert r['U'] < Fraction('471.519994')
print('Exact FCC upper bound PASS')
PY
for s in stillinger-two-scale-pockets-verifier.py \
         stillinger-cycle-averaging-a-slabs-verifier.py \
         stillinger-high-a-packing-tail-verifier.py \
         stillinger-low-a-gap-verifier.py \
         stillinger-low-a-derivative-bounds.py \
         stillinger-gap-global-given-a-verifier.py \
         stillinger-relaxation-box-rational-certificate.py
do
  python3 "$s"
done
"${CXX:-c++}" -O3 -std=c++17 stillinger-high-a-block-verifier.cpp -o "$W/high"
python3 stillinger-high-a-block-replay.py "$W/high"
"${CXX:-c++}" -O3 -std=c++17 stillinger-low-a-tilted-virial-verifier.cpp -o "$W/low"
"$W/low" > "$W/virial"
cat "$W/virial"
grep -Fqx 'PASS 718000000000 772000000000 -1 leaves 15 depth 11 min_signed_margin 178999133781' "$W/virial"
grep -Fqx 'PASS 772200000000 845000000000 1 leaves 16 depth 10 min_signed_margin 300263704488' "$W/virial"
printf '%s\n' 'All Stillinger manuscript certificates PASS'
