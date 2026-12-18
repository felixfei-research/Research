#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 ]]; then
  echo "Usage: $0 BASE_DIR" >&2
  exit 2
fi
here="$(cd -- "$(dirname -- "$0")" && pwd)"
base="$(cd -- "$1" && pwd)"
test "$(git hash-object "$base/RK10.lean")" = 8376f50a67a50a8f3b0a797944c8c37e74ab31ba
test "$(git hash-object "$base/lean-toolchain")" = c00a53503cc3cc776c290056ed21ce7e5d80b083
test "$(git hash-object "$base/lake-manifest.json")" = 0569dd98780d43caa3cb51053a319bf5b0ac2614
test "$(git hash-object "$here/RK10OrderFour.lean")" = 24cc2de95c850999ef58041b0798662d47d74fb3
test "$(git hash-object "$here/RK10OrderFiveObstruction.lean")" = 2161d08c8592915ef5e47d2de6520da8c365c6ca
cd -- "$base"
test "$(lean --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
lean_bin="$(lean --print-prefix)/bin/lean"
test "$("$lean_bin" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
dep_path="$(python3 - "$base" <<'PY'
import json, pathlib, subprocess, sys
base = pathlib.Path(sys.argv[1])
lock = json.loads((base/"lake-manifest.json").read_text())
dirs = []
for p in lock["packages"]:
    checkout = base / lock["packagesDir"] / p["name"]
    head = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()
    if head != p["rev"] or subprocess.check_output(["git", "-C", str(checkout), "status", "--porcelain", "--untracked-files=no"], text=True):
        raise SystemExit("Wrong dependency checkout: " + p["name"])
    build = checkout / ".lake/build/lib/lean"
    if not build.is_dir():
        raise SystemExit("Missing prebuilt dependency: " + p["name"])
    dirs.append(str(build))
if any(":" in d for d in dirs):
    raise SystemExit("Colon in Lean search path entry")
print(":".join(dirs))
PY
)"
scratch="$(mktemp -d "${TMPDIR:-/tmp}/rk10-order.XXXXXXXX")"
trap 'rm -rf -- "$scratch"' EXIT
for module in RK10OrderFour RK10OrderFiveObstruction; do
  cp "$here/$module.lean" "$scratch/"
done
cp "$base/RK10.lean" "$scratch/"
export LEAN_PATH="$scratch:$dep_path"
cd -- "$scratch"
"$lean_bin" -o RK10.olean RK10.lean > base.log 2>&1 || { cat base.log; exit 1; }
test -s RK10.olean
"$lean_bin" -o RK10OrderFour.olean RK10OrderFour.lean > four.log 2>&1 || { cat four.log; exit 1; }
"$lean_bin" -o RK10OrderFiveObstruction.olean RK10OrderFiveObstruction.lean > five.log 2>&1 || { cat five.log; exit 1; }
test -s RK10OrderFour.olean
test -s RK10OrderFiveObstruction.olean
cat base.log four.log five.log
python3 - <<'PY'
import pathlib,re
text = "\n".join(pathlib.Path(name).read_text() for name in ("base.log", "four.log", "five.log"))
for n in ("abscissa_is_row_sum","energy_stable","energy_stable_complex","local_order_four","actual_update_jets","quarticSolution_solves","quartic_actual_local_error","actual_order_five_obstruction"):
    rows=re.findall(r"^\x27RK10\."+n+r"\x27 depends on axioms: \[([^\]]*)\]$",text,re.M)
    if len(rows)!=1 or not set(rows[0].split(", ")) <= {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("Missing or nonstandard theorem audit: "+n)
PY
