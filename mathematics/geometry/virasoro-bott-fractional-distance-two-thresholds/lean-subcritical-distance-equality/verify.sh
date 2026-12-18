#!/usr/bin/env bash
set -euo pipefail
export GIT_OPTIONAL_LOCKS=0
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
: "${LEAN_PACKAGES:?Set LEAN_PACKAGES to a prepared pinned Lake package directory}"
lbin="${LEAN_BIN:-lean}"
crit="$(cd -- "${VIR_CRITICAL_DIR:-../lean-critical-center}" && pwd)"
collapse="$(cd -- "${VIR_COLLAPSE_DIR:-../lean-central-collapse}" && pwd)"
[[ "$("$lbin" --short-version)" == 4.24.0 ]]
[[ "$("$lbin" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
check_inputs() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
  [[ "$(git hash-object -- "$crit/TransportGeometry.lean")" == fd2c0daa846146167cdfae0cae4837975b99637e ]]
  [[ "$(git hash-object -- "$collapse/VirasoroCollapse.lean")" == f90638d0317455959bf5b565ad250cce6a553404 ]]
  [[ "$(git hash-object -- "$crit/lake-manifest.json")" == fe1e895a8a53685fb20ac00c83a4d422606154a0 ]]
  [[ "$(git hash-object -- "$crit/lean-toolchain")" == c00a53503cc3cc776c290056ed21ce7e5d80b083 ]]
  python3 - "$crit/lake-manifest.json" "$LEAN_PACKAGES" <<'PY'
import json, os, subprocess, sys
packages = json.load(open(sys.argv[1]))["packages"]
if len(packages) != 9:
    raise SystemExit("Expected nine locked dependencies")
for p in packages:
    d = os.path.join(sys.argv[2], p["name"])
    head = subprocess.check_output(["git", "-C", d, "rev-parse", "HEAD"], text=True).strip()
    status = subprocess.check_output(["git", "-C", d, "status", "--porcelain", "--untracked-files=no"], text=True)
    if head != p["rev"] or status:
        raise SystemExit("Unexpected dependency revision or tracked changes: " + p["name"])
PY
}
check_inputs
deps="$(python3 - "$crit/lake-manifest.json" "$LEAN_PACKAGES" <<'PY'
import json, os, sys
p = [os.path.abspath(os.path.join(sys.argv[2], d["name"], ".lake", "build", "lib", "lean"))
     for d in json.load(open(sys.argv[1]))["packages"]]
if not os.path.isdir(os.path.join(sys.argv[2], "mathlib", ".lake", "build", "lib", "lean")):
    raise SystemExit("Prepared Mathlib build directory missing")
print(os.pathsep.join(x for x in p if os.path.isdir(x)))
PY
)"
export LEAN_PATH="$out:$deps"
cp -- "$crit/TransportGeometry.lean" "$collapse/VirasoroCollapse.lean" "$out/"
for m in TransportGeometry VirasoroCollapse; do
  (cd "$out"; "$lbin" -j1 -s65536 -o "$out/$m.olean" "$m.lean")
done
for m in VirasoroRightTranslation VirasoroPathLengths VirasoroDistanceInfima VirasoroActualLoops VirasoroDistanceEquality VirasoroFiber; do
  "$lbin" -j1 -s65536 -o "$out/$m.olean" "$m.lean"
done
"$lbin" -j1 -s65536 VerifyVirasoroDistanceEquality.lean | tee "$out/audit.txt"
python3 - "$out/audit.txt" <<'PY'
import re, sys
s = open(sys.argv[1]).read()
for n in ("actual_intermediate_central_fibers","actual_circle_distance_equality","actual_lift_distance_equality","actual_short_central_loop",
          "actual_center_correction","BasePath.horizontalLift","CentralLeg.right_sameLength",
          "BaseLeg.rightCocycle_derivative"):
    key = "VirasoroDistance." + n
    a = re.findall(re.escape("'" + key + "' depends on axioms:") + r"\s*\[([^\]]*)\]", s)
    if len(a) != 1 or [x.strip() for x in a[0].split(",")] != ["propext", "Classical.choice", "Quot.sound"]:
        raise SystemExit("Unexpected named axiom report: " + key)
if "sorryAx" in s:
    raise SystemExit("Unexpected sorryAx")
PY
check_inputs
