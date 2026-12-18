#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lock=lake-manifest.json
check_lock() {
  test -f "$lock" || { echo "Missing committed Lake lockfile" >&2; exit 1; }
  test "$(git hash-object "$lock")" = c74d488a14ca0318502d0c5c6692bbf6f60d50f1 ||
    { echo "Lake lockfile does not match the pinned package" >&2; exit 1; }
}
check_lock
command -v python3 >/dev/null
check_compiler() {
case "$(lean --version)" in
  *"version 4.24.0,"*"797c613eb9b6d4ec95db23e3e00af9ac6657f24b"*) ;;
  *) echo "Unexpected Lean compiler" >&2; exit 1;;
esac
}
check_compiler
check_dependencies() {
  python3 - "$1" <<'PY'
import json, pathlib, subprocess, sys
lock = json.loads(pathlib.Path("lake-manifest.json").read_text())
for package in lock["packages"]:
    path = pathlib.Path(lock["packagesDir"]) / package["name"]
    if not path.exists() and sys.argv[1] == "existing":
        continue
    actual = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
    if actual != package["rev"]:
        raise SystemExit(f"Incorrect checkout: {package['name']}")
    if subprocess.check_output(["git", "-C", str(path), "status", "--porcelain", "--untracked-files=no"], text=True):
        raise SystemExit(f"Tracked modifications: {package['name']}")
PY
}
check_dependencies existing
lake build
check_compiler
check_lock
check_dependencies all
audit="$(lake env lean BCCWave.lean)"
printf '%s\n' "$audit"
printf '%s\n' "$audit" | python3 -c '
import re, sys
text = sys.stdin.read()
names = {"BCCCloud.duhamel_continuous", "BCCCloud.duhamelIter_continuous", "BCCCloud.duhamelIter_factorial", "BCCCloud.duhamelIter_summable", "BCCCloud.velocityIter_comparison", "BCCCloud.velocity_sum_comparison", "BCCCloud.actual_velocity_displacement_series", "BCCCloud.kernel_mass", "BCCCloud.kernel_support", "BCCCloud.duhamel_kernel_identity", "BCCCloud.duhamel_sub", "BCCCloud.bounded_mild_uniqueness_on_slab", "BCCCloud.duhamel_tendsto_of_slab", "BCCCloud.displacement_mild", "BCCCloud.displacement_continuous_bounded_slab", "BCCCloud.bounded_mild_uniqueness_continuousOn", "BCCCloud.displacement_is_unique_mild"}
approved = {"propext", "Classical.choice", "Quot.sound"}
rows = re.findall(r"^\x27([^\x27]+)\x27 depends on axioms: \[([^\]]*)\]$", text, re.M)
for name in names:
    matches = [rhs for key, rhs in rows if key == name]
    if len(matches) != 1 or not set(matches[0].split(", ")) <= approved:
        raise SystemExit("Missing or nonstandard theorem audit: " + name)
'
check_lock
check_dependencies all
check_compiler
