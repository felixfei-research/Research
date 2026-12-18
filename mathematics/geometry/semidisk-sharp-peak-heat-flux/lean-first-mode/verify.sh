#!/usr/bin/env bash
set -euo pipefail
export GIT_OPTIONAL_LOCKS=0
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
: "${LEAN_PACKAGES:?Set LEAN_PACKAGES to a prepared pinned Lake package directory}"
lbin="${LEAN_BIN:-lean}"
vir="$(cd -- "${VIRASORO_ROOT:-../../virasoro-bott-fractional-distance-two-thresholds}" && pwd)"
manifest="$vir/lean-critical-center/lake-manifest.json"
[[ "$("$lbin" --short-version)" == 4.24.0 ]]
[[ "$("$lbin" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
check_inputs() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
  [[ "$(git hash-object -- "$vir/lean-central-collapse/VirasoroCollapse.lean")" == f90638d0317455959bf5b565ad250cce6a553404 ]]
  [[ "$(git hash-object -- "$vir/lean-critical-center/TransportGeometry.lean")" == fd2c0daa846146167cdfae0cae4837975b99637e ]]
  [[ "$(git hash-object -- "$vir/lean-critical-center/lake-manifest.json")" == fe1e895a8a53685fb20ac00c83a4d422606154a0 ]]
  [[ "$(git hash-object -- "$vir/lean-critical-center/lean-toolchain")" == c00a53503cc3cc776c290056ed21ce7e5d80b083 ]]
  [[ "$(git hash-object -- "$vir/lean-subcritical-distance-equality/SmoothParametric.lean")" == a9f231cccf6ae45f0406caaaaf1597886e81238a ]]
  [[ "$(git hash-object -- "$vir/lean-subcritical-distance-equality/VirasoroActualLoops.lean")" == 681b731632add55d1f992e9da33bb90c1622b90f ]]
  [[ "$(git hash-object -- "$vir/lean-subcritical-distance-equality/VirasoroDistanceEquality.lean")" == eaab96231a61eaf10aaa6fc7136070bdca43186a ]]
  [[ "$(git hash-object -- "$vir/lean-subcritical-distance-equality/VirasoroDistanceInfima.lean")" == 0ed1803b9fada75f2a692ae0552ac6482de21615 ]]
  [[ "$(git hash-object -- "$vir/lean-subcritical-distance-equality/VirasoroPathLengths.lean")" == 85f26eee3462b3a4a3b58282f8772aaa2edb9046 ]]
  [[ "$(git hash-object -- "$vir/lean-subcritical-distance-equality/VirasoroRightTranslation.lean")" == 8a749865c3b0ae9722e47312e837c9089507e75d ]]
  python3 - "$manifest" "$LEAN_PACKAGES" <<'PY'
import json, os, subprocess, sys
packages = json.load(open(sys.argv[1]))["packages"]
if len(packages) != 9:
    raise SystemExit("Expected nine locked dependencies")
for p in packages:
    path = os.path.join(sys.argv[2], p["name"])
    revision = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    status = subprocess.check_output(["git", "-C", path, "status", "--porcelain", "--untracked-files=no"], text=True)
    if revision != p["rev"] or status:
        raise SystemExit("Unexpected dependency revision or tracked changes: " + p["name"])
PY
}
check_inputs
deps="$(python3 - "$manifest" "$LEAN_PACKAGES" <<'PY'
import json, os, sys
paths = [os.path.abspath(os.path.join(sys.argv[2], p["name"], ".lake", "build", "lib", "lean"))
         for p in json.load(open(sys.argv[1]))["packages"]]
if not os.path.isdir(os.path.join(sys.argv[2], "mathlib", ".lake", "build", "lib", "lean")):
    raise SystemExit("Prepared Mathlib build directory missing")
print(os.pathsep.join(p for p in paths if os.path.isdir(p)))
PY
)"
export LEAN_PATH="$out:$deps"
cp -- "$vir/lean-critical-center/TransportGeometry.lean" "$vir/lean-central-collapse/VirasoroCollapse.lean" "$out/"
for m in VirasoroRightTranslation VirasoroPathLengths VirasoroDistanceInfima VirasoroActualLoops VirasoroDistanceEquality SmoothParametric; do
  cp -- "$vir/lean-subcritical-distance-equality/$m.lean" "$out/"
done
for m in TransportGeometry VirasoroCollapse VirasoroRightTranslation VirasoroPathLengths VirasoroDistanceInfima VirasoroActualLoops VirasoroDistanceEquality SmoothParametric; do
  (cd "$out"; "$lbin" -j1 -s65536 -o "$out/$m.olean" "$m.lean")
done
for m in SemidiskBessel SemidiskRoot SemidiskModel SemidiskDifferential SemidiskNormalization SemidiskPeak SemidiskGround SemidiskVariationalLower SemidiskWeak SemidiskApproximation SemidiskVariationalUpper SemidiskFirstMode SemidiskMidpoint; do
  "$lbin" -j1 -s65536 -o "$out/$m.olean" "$m.lean"
done
"$lbin" -j1 -s65536 VerifySemidiskFirstMode.lean | tee "$out/audit.txt"
python3 - "$out/audit.txt" <<'PY'
import re, sys
s = open(sys.argv[1]).read()
for n in ("actual_semidisk_first_mode_attainment", "actual_mode_in_dirichlet_form_closure",
          "midpoint_peak_positive_length", "rayleigh_first_root", "weak_mode",
          "model_pointwise_helmholtz", "norm_model_exact", "exists_first_positive_j1_zero"):
    key = "SemidiskModel." + n
    a = re.findall(re.escape("'" + key + "' depends on axioms:") + r"\s*\[([^\]]*)\]", s)
    if len(a) != 1 or [x.strip() for x in a[0].split(",")] != ["propext", "Classical.choice", "Quot.sound"]:
        raise SystemExit("Unexpected named axiom report: " + key)
if "sorryAx" in s:
    raise SystemExit("Unexpected sorryAx")
PY
check_inputs
