#!/usr/bin/env bash
set -euo pipefail
root="$(cd -- "$(dirname -- "$0")" && pwd -P)"
base="$(cd -- "${CONE_BASE_SOURCE:-$root/../lean-cone-ellipse-metric}" && pwd -P)"
: "${LEAN_PACKAGES:?Set LEAN_PACKAGES to the prepared pinned dependencies}"
lbin="${LEAN_BIN:-lean}"
[[ "$("$lbin" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ "$(git hash-object "$base/SpinCone.lean")" == 43dff1076c61c2fa5151b2e9704c08f3bfa1e4d9 ]]
[[ "$(git hash-object "$base/ConeEllipse.lean")" == 71c62b592924fd4718b0dde8a1199d06dac5f06b ]]
[[ "$(git hash-object "$base/WarpedMetric.lean")" == 1d3115db075fc6575e60404b3e48ce7f737435e9 ]]
[[ "$(git hash-object "$base/ConeOperator.lean")" == 9ac75e7d90a2d39881a60b55e45b8dbd4b58696f ]]
[[ "$(git hash-object "$base/lake-manifest.json")" == 7cf0e665d87b8b233992114a8d6ed770e2ad1bd5 ]]
[[ "$(git hash-object "$root/ConeEinstein.lean")" == e00114702f77ca0712a5f768dd258c3ace485ff3 ]]
[[ "$(git hash-object "$root/VerifyConeEinstein.lean")" == e324c08a70ebdd0ef9d90bd4eeb9cf0acb74ba60 ]]
deps="$(python3 - "$base/lake-manifest.json" "$LEAN_PACKAGES" <<'PY'
import json, os, subprocess, sys
pins=json.load(open(sys.argv[1]))["packages"]
assert len(pins)==9
out=[]
for pin in pins:
    d=os.path.abspath(os.path.join(sys.argv[2],pin["name"]))
    assert subprocess.check_output(["git","-C",d,"rev-parse","HEAD"],text=True).strip()==pin["rev"]
    subprocess.run(["git","-C",d,"diff","--quiet","HEAD","--"],check=True)
    lib=os.path.join(d,".lake","build","lib","lean")
    if os.path.isdir(lib): out.append(lib)
    elif pin["name"]!="Cli": raise SystemExit("Prepared build missing: "+pin["name"])
print(os.pathsep.join(out))
PY
)"
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
cp -- "$base/SpinCone.lean" "$base/ConeEllipse.lean" "$base/WarpedMetric.lean" "$base/ConeOperator.lean" "$root/ConeEinstein.lean" "$root/VerifyConeEinstein.lean" "$out/"
cd -- "$out"
export LEAN_PATH="$out:$deps"
for mod in SpinCone ConeEllipse WarpedMetric ConeOperator ConeEinstein; do
  "$lbin" -j1 -s65536 -o "$mod.olean" "$mod.lean"
done
"$lbin" -j1 -s65536 VerifyConeEinstein.lean | tee audit.log
for thm in explicit_cone_not_einstein ric_radial_value ric_tangent_value; do
  grep -Fx "'ConeEinstein.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
done
