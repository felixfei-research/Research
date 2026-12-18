#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
baseline="$(cd "$here/../lean" && pwd)"
formula="$(cd "$here/../lean-circumradius-formula" && pwd)"
necessity="$(cd "$here/../lean-circumradius-dirichlet-necessity" && pwd)"
diameter="$(cd "$here/../lean-circumradius-diameter-minimum" && pwd)"
perimeter="$(cd "$here/../lean-circumradius-perimeter" && pwd)"
deps="$(cd "${1:-$baseline/.lake/packages}" && pwd)"
leanbin="${LEAN_BIN:-lean}"
leanbin="$(command -v "$leanbin")"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
inputs() {
  test "$("$leanbin" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
  test "$(git hash-object "$baseline/lean-toolchain")" = c00a53503cc3cc776c290056ed21ce7e5d80b083
  test "$(git hash-object "$baseline/lake-manifest.json")" = 368ef2f55fe20a413d6575798d6c2b855561ca12


  test "$(git hash-object "$formula/CircumradiusActualViscosityEigenvalue.lean")" = 72efad1f6eabdc08dad6ea076bf2677520c04f64
  test "$(git hash-object "$necessity/CircumradiusCriticalDirichletNecessity.lean")" = 0d6ebc0300c3a3687ecdcd7001ec629a922b51dd
  test "$(git hash-object "$diameter/CircumradiusDiameterMinimum.lean")" = 2deb09848d396fbe1cd5686d3c2358d03e62f430
  test "$(git hash-object "$perimeter/CircumradiusPerimeter.lean")" = 12c80864421bcc040fefd2173658dbc2f32be433
  test "$(git hash-object "$here/CircumradiusReuleaux.lean")" = acb58f076fbc88507f3d3e836f23320417e15740
  python3 - "$baseline/lake-manifest.json" "$deps" <<'PY'
import json, pathlib, subprocess, sys
lock, root = map(pathlib.Path, sys.argv[1:])
paths = []
for p in json.loads(lock.read_text())["packages"]:
    checkout = root / p["name"]
    git = lambda *args: subprocess.run(["git", "-C", str(checkout), *args],
                                       text=True, capture_output=True, check=True).stdout.strip()
    if git("rev-parse", "HEAD") != p["rev"] or git("status", "--porcelain", "--untracked-files=all"):
        raise SystemExit("dependency revision or tracked source mismatch: " + p["name"])
    lib = checkout / ".lake" / "build" / "lib" / "lean"
    if not lib.is_dir():
        raise SystemExit("prepared official Lean dependency cache missing: " + p["name"])
    paths.append(str(lib))
print(":".join(paths))
PY
}
paths="$(inputs)"
export LEAN_PATH="$tmp:$paths"
cd "$tmp"
cp "$here/CircumradiusActualViscosityEigenvalue.lean" .
cp "$necessity/CircumradiusCriticalDirichletNecessity.lean" .
cp "$diameter/CircumradiusDiameterMinimum.lean" .
cp "$perimeter/CircumradiusPerimeter.lean" .
cp "$here/CircumradiusReuleaux.lean" .
"$leanbin" -j1 -o CircumradiusActualViscosityEigenvalue.olean CircumradiusActualViscosityEigenvalue.lean >base.log 2>&1 || { cat base.log >&2; exit 1; }
test -f CircumradiusActualViscosityEigenvalue.olean
"$leanbin" -j1 -o CircumradiusCriticalDirichletNecessity.olean CircumradiusCriticalDirichletNecessity.lean >check.log 2>&1 || { cat check.log >&2; exit 1; }
test -f CircumradiusCriticalDirichletNecessity.olean
"$leanbin" -j1 -o CircumradiusDiameterMinimum.olean CircumradiusDiameterMinimum.lean >diam.log 2>&1 || { cat diam.log >&2; exit 1; }
test -f CircumradiusDiameterMinimum.olean
"$leanbin" -j1 -o CircumradiusPerimeter.olean CircumradiusPerimeter.lean >perim.log 2>&1 || { cat perim.log >&2; exit 1; }
test -f CircumradiusPerimeter.olean
"$leanbin" -j1 -o CircumradiusReuleaux.olean CircumradiusReuleaux.lean >reu.log 2>&1 || { cat reu.log >&2; exit 1; }
test -f CircumradiusReuleaux.olean
test "$(git hash-object CircumradiusReuleaux.lean)" = acb58f076fbc88507f3d3e836f23320417e15740
test "$(git hash-object CircumradiusPerimeter.lean)" = 12c80864421bcc040fefd2173658dbc2f32be433
test "$(git hash-object CircumradiusDiameterMinimum.lean)" = 2deb09848d396fbe1cd5686d3c2358d03e62f430
test "$(git hash-object CircumradiusCriticalDirichletNecessity.lean)" = 0d6ebc0300c3a3687ecdcd7001ec629a922b51dd
test "$(git hash-object CircumradiusActualViscosityEigenvalue.lean)" = 72efad1f6eabdc08dad6ea076bf2677520c04f64
test "$(inputs)" = "$paths"
audit_log() {
  python3 - "$1" "$2" <<'PY'
import pathlib, re, sys
path, name = sys.argv[1:]
log = pathlib.Path(path).read_text()
prefix = r"(?m)^[ \t]*'" + re.escape(name) + r"'\s+depends\s+on\s+axioms\s*:"
matches = list(re.finditer(prefix, log))
expected = ["propext", "Classical.choice", "Quot.sound"]
body = re.match(r"\s*\[([^\[\]]*)\][ \t]*(?=\r?\n|\Z)", log[matches[0].end():]) if len(matches) == 1 else None
if "sorryAx" in log or not body or [item.strip() for item in body.group(1).split(",")] != expected:
    print(f"{path}: expected exactly one standard axiom audit for {name}; found {len(matches)} named audit headers", file=sys.stderr)
    print(log, file=sys.stderr, end="" if log.endswith("\n") else "\n")
    raise SystemExit(1)
print(f"'{name}' depends on axioms: [{', '.join(expected)}]")
PY
}
audit_log base.log Circumradius.largest_hessian_principal_eigenvalue_eq_circumradius
audit_log base.log Circumradius.largest_hessian_condition_rayleigh_equivalent
audit_log check.log Circumradius.no_positive_critical_viscosity_supersolution_zero_trace_at_boundary_center
audit_log check.log Circumradius.critical_positive_zero_boundary_trace_requires_interior_center
audit_log diam.log Circumradius.largest_hessian_diameter_lower_and_simplex_iff
audit_log diam.log Circumradius.full_regular_simplex_interior_realizes_diameter_minimum
audit_log perim.log Circumradius.largest_hessian_exact_perimeter_sInf
audit_log perim.log Circumradius.largest_hessian_perimeter_infimum_nonattainment
audit_log perim.log Circumradius.shrinkingRectangleEigenvalue_limit
audit_log reu.log Circumradius.reuleaux_body_has_exact_constant_width
audit_log reu.log Circumradius.open_reuleaux_attains_sharp_planar_diameter
audit_log reu.log Circumradius.constant_width_diameter_minimizer_is_congruent_to_reuleaux
