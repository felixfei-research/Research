#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
: "${LEAN_PACKAGES:?Set LEAN_PACKAGES to an already prepared pinned Lake package directory}"
lbin="${LEAN_BIN:-lean}"
[[ "$("$lbin" --short-version)" == 4.24.0 ]]
[[ "$("$lbin" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
O="$(mktemp -d)"
trap 'rm -rf -- "$O"' EXIT
check_inputs() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c SHA256SUMS
  else
    shasum -a 256 -c SHA256SUMS
  fi
  python3 - "$LEAN_PACKAGES" <<'PY'
import json, os, subprocess, sys
pinned = json.load(open("lake-manifest.json"))["packages"]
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
deps="$(python3 - "$LEAN_PACKAGES" <<'PY'
import json, os, sys
p = [os.path.abspath(os.path.join(sys.argv[1],d["name"],".lake","build","lib","lean")) for d in json.load(open("lake-manifest.json"))["packages"]]
if not os.path.isdir(os.path.abspath(os.path.join(sys.argv[1],"mathlib",".lake","build","lib","lean"))):
    raise SystemExit("Prepared Mathlib build directory is missing")
print(os.pathsep.join(x for x in p if os.path.isdir(x)))
PY
)"
export LEAN_PATH="$O:$deps"
base="${WILSON_TORUS_LIFT:-../lean/WilsonTorusLift.lean}"
[[ "$(git hash-object -- "$base")" == 23e769a5c9798ce7ce9ca7b1dbed2de5ce23be81 ]]
cp -- "$base" "$O/WilsonTorusLift.lean"
(cd "$O"; "$lbin" -j1 -o "$O/WilsonTorusLift.olean" WilsonTorusLift.lean)
for m in WilsonOneDim WilsonLaw WilsonTensorization WilsonTilt WilsonHaar WilsonGauge WilsonDerivativeLift WilsonEdgeMap WilsonEdgeDerivative WilsonEdgeDescent WilsonProductDensity WilsonRepresentative WilsonEdgePoincare; do
  "$lbin" -j1 -o "$O/$m.olean" "$m.lean"
done
"$lbin" -j1 VerifyWilsonEdgePoincare.lean | tee "$O/audit.txt"
python3 - "$O/audit.txt" <<'PY'
import re, sys
s = open(sys.argv[1]).read()
for name in ("WilsonUpper.actual_Wilson_edge_poincare_area", "WilsonUpper.actual_Wilson_edge_poincare", "WilsonUpper.actual_Wilson_edge_pushforward", "WilsonUpper.actual_Wilson_representative_pushforward", "WilsonUpper.actual_edgeGauge_fiber", "WilsonUpper.edge_deriv_fiber", "WilsonUpper.actual_quotient_directional_chain"):
    a = re.findall(re.escape("'" + name + "' depends on axioms:") + r"\s*\[([^\]]*)\]", s)
    if len(a) != 1 or [x.strip() for x in a[0].split(",")] != ["propext", "Classical.choice", "Quot.sound"]:
        raise SystemExit("Unexpected named axiom report: " + name)
if "sorryAx" in s:
    raise SystemExit("Unexpected sorryAx")
PY
check_inputs
