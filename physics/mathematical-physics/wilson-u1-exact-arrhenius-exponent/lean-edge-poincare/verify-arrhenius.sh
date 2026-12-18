#!/usr/bin/env bash
set -euo pipefail
export GIT_OPTIONAL_LOCKS=0
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
: "${LEAN_PACKAGES:?Set LEAN_PACKAGES to an already prepared pinned Lake package directory}"
lbin="${LEAN_BIN:-lean}"
upper="$(cd -- "${WILSON_UPPER_DIR:-.}" && pwd)"
[[ "$("$lbin" --short-version)" == 4.24.0 ]]
[[ "$("$lbin" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
O="$(mktemp -d)"
trap 'rm -rf -- "$O"' EXIT
check_inputs() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c ARRHENIUS-SHA256SUMS
  else
    shasum -a 256 -c ARRHENIUS-SHA256SUMS
  fi
  python3 - "$LEAN_PACKAGES" "$upper" <<'PY'
import hashlib, json, os, subprocess, sys
from pathlib import Path
upper = Path(sys.argv[2])
expected = {'WilsonOneDim.lean': '8899940435e7df2ba3d3bddc0127d1188c56d0d083676094d3b358012b5e4c82', 'WilsonLaw.lean': '818f4d08a804198250f88e2e79f4ac765f6c3b61025c35c3030fa0f3e29f441c', 'WilsonTensorization.lean': '4c422d26199e28d4132dc3ff5782f0e15990b41e7d349dcce7782b920e6a7cd1', 'WilsonTilt.lean': 'fd1f3e651841518ac03ebf282468b7df57801dc95a6a3c8423157e7a2855f4c1', 'WilsonHaar.lean': 'f0f9c2bb1fabcd506874234cd8949ad52217e859ca1f06abc815fb47becabd2e', 'WilsonGauge.lean': 'ae1299a085c719d8778f13b5db143997f6aa41b64dced8dbdeba112a386f6471', 'WilsonDerivativeLift.lean': 'cc9a5a1c30d4b06f03ef0ce27a6e7ec8fef3c1529ed0e8a0a740c3ccc9865284', 'WilsonEdgeMap.lean': 'cbb5fbdf47d4d7acc19e6c00c2571e56203d48306dd04216189b6fb06630d0d4', 'WilsonEdgeDerivative.lean': '8b73f8de0f54ede0d2917dccb9c7a3986bd43f78311413716f9624095f58f986', 'WilsonEdgeDescent.lean': 'db78e57df09328cf1097c9586fd0cdb1650a4be6c43bf247020348a9ec596b07', 'WilsonProductDensity.lean': '74b59264695ef50b8cf3bbd167c98568689ea39af74a6cb1470347091ad9688b', 'WilsonRepresentative.lean': '3c5d0602e77cfcc042e63e229a7de396cdc1cef69dfda81639d09de0bf4ba261', 'WilsonEdgePoincare.lean': '7fd397a00ebcc770a49a8af93af1eff3d08be3ab9f9eaceadfff20ec8715762d', 'lake-manifest.json': 'a1cb95b684d37c0a7ffd4452e811cf5264be184542f4390e98a80a03afde3174', 'lean-toolchain': '42779d67b81608af8a12aa4328d2ab47ca201925b3b2bd68369587b5340bb434'}
for name, digest in expected.items():
    if hashlib.sha256((upper/name).read_bytes()).hexdigest() != digest:
        raise SystemExit("Unexpected existing source or lock: " + name)
pinned = json.load(open(upper/"lake-manifest.json"))["packages"]
if len(pinned) != 9:
    raise SystemExit("Lock must describe nine dependencies")
for dep in pinned:
    d = os.path.join(sys.argv[1], dep["name"])
    head = subprocess.check_output(["git","-C",d,"rev-parse","HEAD"], text=True).strip()
    status = subprocess.check_output(["git","-C",d,"status","--porcelain","--untracked-files=no"], text=True)
    if head != dep["rev"] or status:
        raise SystemExit("Unexpected dependency revision or tracked changes: " + dep["name"])
PY
}
check_inputs
deps="$(python3 - "$LEAN_PACKAGES" "$upper" <<'PY'
import json, os, sys
p = [os.path.abspath(os.path.join(sys.argv[1],d["name"],".lake","build","lib","lean")) for d in json.load(open(os.path.join(sys.argv[2],"lake-manifest.json")))["packages"]]
if not os.path.isdir(os.path.abspath(os.path.join(sys.argv[1],"mathlib",".lake","build","lib","lean"))):
    raise SystemExit("Prepared Mathlib build directory is missing")
print(os.pathsep.join(x for x in p if os.path.isdir(x)))
PY
)"
export LEAN_PATH="$O:$deps"
base="${WILSON_TORUS_LIFT:-$upper/../lean/WilsonTorusLift.lean}"
[[ "$(git hash-object -- "$base")" == 23e769a5c9798ce7ce9ca7b1dbed2de5ce23be81 ]]
cp -- "$base" "$O/WilsonTorusLift.lean"
(cd "$O"; "$lbin" -j1 -o "$O/WilsonTorusLift.olean" WilsonTorusLift.lean)
for m in WilsonOneDim WilsonLaw WilsonTensorization WilsonTilt WilsonHaar WilsonGauge WilsonDerivativeLift WilsonEdgeMap WilsonEdgeDerivative WilsonEdgeDescent WilsonProductDensity WilsonRepresentative WilsonEdgePoincare; do
  cp -- "$upper/$m.lean" "$O/$m.lean"
  (cd "$O"; "$lbin" -j1 -o "$O/$m.olean" "$m.lean")
done
for m in WilsonParityDensity WilsonParityObservable WilsonParitySectors WilsonParitySymmetry WilsonParityTransport WilsonParityMass WilsonParityEnergy WilsonParityLower WilsonArrhenius; do
  "$lbin" -j1 -o "$O/$m.olean" "$m.lean"
done
"$lbin" -j1 VerifyWilsonArrhenius.lean | tee "$O/audit.txt"
python3 - "$O/audit.txt" <<'PY'
import re, sys
s = open(sys.argv[1]).read()
for name in ('WilsonUpper.wilson_arrhenius', 'WilsonUpper.wilson_edges_eventual_lower', 'WilsonUpper.actual_edges_lower_bound', 'WilsonUpper.actual_parity_energy', 'WilsonUpper.actual_parity_mass', 'WilsonUpper.parityObservable_chart_smooth', 'WilsonUpper.edgeShift_Gibbs', 'WilsonUpper.actual_Wilson_edge_poincare_area'):
    a = re.findall(re.escape("'" + name + "' depends on axioms:") + r"\s*\[([^\]]*)\]", s)
    if len(a) != 1 or [x.strip() for x in a[0].split(",")] != ["propext", "Classical.choice", "Quot.sound"]:
        raise SystemExit("Unexpected named axiom report: " + name)
if "sorryAx" in s:
    raise SystemExit("Unexpected sorryAx")
PY
check_inputs
