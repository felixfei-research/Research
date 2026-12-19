#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
paper=${GINIBRE_PAPER_ROOT:-"$here/.."}
paper=$(CDPATH='' cd -- "$paper" && pwd)
deps=${DEPENDENCY_ROOT:-"$paper/lean-exact-wall-probability/.lake/packages"}
bulk=${GINIBRE_BULK_ROOT:-"$paper/lean-bulk-laplace-functional"}
bulk=$(CDPATH='' cd -- "$bulk" && pwd)
airy=${GINIBRE_AIRY_ROOT:-"$paper/lean-supercritical-marked-airy"}
airy=$(CDPATH='' cd -- "$airy" && pwd)
critical=$(CDPATH='' cd -- "$paper/lean-critical-marked-airy" && pwd)
strip=$(CDPATH='' cd -- "$paper/lean-supercritical-whole-strip" && pwd)
criticalstrip=$(CDPATH='' cd -- "$paper/lean-critical-whole-strip" && pwd)
weakstrip=$(CDPATH='' cd -- "$paper/lean-weak-strip-law" && pwd)
joint=$(CDPATH='' cd -- "$paper/lean-joint-max-mark" && pwd)
scalar=$(CDPATH='' cd -- "$paper/lean-largest-coordinate-tracy-widom" && pwd)
deps=$(CDPATH='' cd -- "$deps" && pwd)
lock="$paper/lean-exact-wall-probability/lake-manifest.json"
test "$(lean --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
test "$(git hash-object "$lock")" = edcf97e1242693de4239c09b6fc34d0558863970

dep_path=$(python3 - "$deps" "$lock" <<'PY'
import json, pathlib, subprocess, sys
root, lock = map(pathlib.Path, sys.argv[1:])
packages = json.loads(lock.read_text())["packages"]
if len(packages) != 9:
    raise SystemExit("Expected exactly nine locked dependencies")
paths = []
for pkg in packages:
    d = root / pkg["name"]
    revision = subprocess.check_output(["git", "-C", str(d), "rev-parse", "HEAD"], text=True).strip()
    dirty = subprocess.check_output(["git", "-C", str(d), "status", "--porcelain", "--untracked-files=no"], text=True)
    out = d / ".lake/build/lib/lean"
    if revision != pkg["rev"] or dirty or not out.is_dir():
        raise SystemExit(f"Dependency preflight failed: {pkg['name']}")
    paths.append(str(out))
print(":".join(paths))
PY
)

out=$(mktemp -d)
trap 'rm -rf "$out"' 0
copy_incumbent() {
  src=$1 pin=$2
  test "$(git hash-object "$paper/$src")" = "$pin"
  cp -- "$paper/$src" "$out/"
}
copy_incumbent lean-exact-wall-probability/GinibreWall.lean 6c7f7e20e64fb2d11261791c8a78f1263cb34555
copy_incumbent lean/NilpotentTrace.lean f9705ced936aebbf54ec2049e0a951df183602c5
copy_incumbent lean-wall-free-energy/GinibreGramBridge.lean 92ac06ede886f96708557f1029fa831933d56072
cp -- "$here/REPLAY-ORDER.txt" "$here/SOURCES.sha256" "$out/"
while IFS= read -r m; do
  case "$m" in
    GinibreBulkDpp*|VerifyGinibreBulkDpp) cp -- "$here/$m.lean" "$out/" ;;
    GinibreBulk*) cp -- "$bulk/$m.lean" "$out/" ;;
    GinibreEdgeWeak*) cp -- "$weakstrip/$m.lean" "$out/" ;;
    GinibreEdgeMaxMark*) cp -- "$joint/$m.lean" "$out/" ;;
    GinibreEdgeMax*) cp -- "$scalar/$m.lean" "$out/" ;;
    GinibreEdgeCriticalTail*|GinibreEdgeCriticalCaccioppoli) cp -- "$criticalstrip/$m.lean" "$out/" ;;
    GinibreEdgeCritical*|GinibreEdgeCutoffTaylor) cp -- "$critical/$m.lean" "$out/" ;;
    GinibreEdgeStrip*) cp -- "$strip/$m.lean" "$out/" ;;
    GinibreEdge*) cp -- "$airy/$m.lean" "$out/" ;;
  esac
done < "$out/REPLAY-ORDER.txt"

cd "$out"
python3 - <<'PY'
import hashlib, pathlib
p = pathlib.Path(".")
for line in (p / "SOURCES.sha256").read_text().splitlines():
    digest, name = line.split("  ", 1)
    if hashlib.sha256((p / name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Source hash mismatch: {name}")
PY
export LEAN_PATH="$out:$dep_path"
while IFS= read -r m; do
  case "$m" in
    VerifyGinibreBulkDpp)
      if ! lean -j1 -s65536 "$m.lean" > audit.log 2>&1; then
        cat audit.log >&2
        exit 1
      fi
      cat audit.log ;;
    *) lean -j1 -s65536 -o "$m.olean" "$m.lean" ;;
  esac
done < REPLAY-ORDER.txt
python3 - <<'PY'
import pathlib, re
a = pathlib.Path("audit.log").read_text()
wanted = {
    "GinibreWall.bulkWallPhysicalFeature_isometry",
    "GinibreWall.bulkWallPhysicalFeature_local_trace",
    "GinibreWall.bulkPrintedKernel_eq_physical_feature_Gram",
    "GinibreWall.bulkActual_projection_dpp_reference",
    "GinibreWall.bulkActual_ginibre_converges_on_compact_windows",
}
lines = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", a, flags=re.S)
if len(lines) != len(wanted) or {n for n, _ in lines} != wanted:
    raise SystemExit("Expected exact endpoint audit reports")
allow = {"propext", "Classical.choice", "Quot.sound"}
for name, axioms in lines:
    if not {x.strip() for x in axioms.split(",")} <= allow:
        raise SystemExit(f"Unexpected axiom for {name}: {axioms}")
PY
