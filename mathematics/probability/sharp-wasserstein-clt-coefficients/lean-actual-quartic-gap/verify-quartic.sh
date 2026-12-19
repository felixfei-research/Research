#!/usr/bin/env bash
set -euo pipefail

if [ "$#" != 2 ]; then echo "usage: $0 OFFICIAL_RESEARCH_CHECKOUT PREPARED_PACKAGES_DIR" >&2; exit 2; fi
here="$(cd -- "$(dirname -- "$0")" && pwd)"
public="$(cd -- "$1" && pwd)/mathematics/probability/sharp-wasserstein-clt-coefficients/lean-actual-strict-hermite-gap"
packages="$(cd -- "$2" && pwd)"
lean="$(command -v "${LEAN:-lean}")"
[ "$("$lean" --githash)" = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b" ]
[ "$(git hash-object "$here/lake-manifest.json")" = "758c2d918403321205e13f8333d3c89b86df4983" ]
(cd -- "$here" && shasum -a 256 -c SHA256SUMS)
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
dep_path="$(python3 - "$here/lake-manifest.json" "$packages" <<'PY'
import json, os, pathlib, subprocess, sys
lock = json.loads(pathlib.Path(sys.argv[1]).read_text())
base = pathlib.Path(sys.argv[2])
out = []
for row in lock["packages"]:
    p = base / row["name"]
    rev = subprocess.check_output(["git","-C",str(p),"rev-parse","HEAD"], text=True).strip()
    if rev != row["rev"]:
        raise SystemExit("Wrong package revision: " + row["name"])
    status = subprocess.check_output(["git","-C",str(p),"status","--porcelain","--untracked-files=no"], text=True)
    if status:
        raise SystemExit("Dirty tracked package: " + row["name"])
    lib = p / ".lake/build/lib/lean"
    if not lib.is_dir():
        raise SystemExit("Missing prepared package library: " + row["name"])
    out.append(str(lib))
print(os.pathsep.join(out))
PY
)"
export LEAN_PATH="$scratch:$dep_path"
while IFS=$'\t' read -r name sha; do
    [ "$(git hash-object "$public/$name")" = "$sha" ]
    cp -- "$public/$name" "$scratch/$name"
done < "$here/public-providers.tsv"
while IFS= read -r name; do cp -- "$here/$name" "$scratch/$name"; done < "$here/modules.txt"
cd -- "$scratch"
while IFS=$'\t' read -r name _; do
    "$lean" -j1 -o "${name%.lean}.olean" "$name" > "$name.log" 2>&1 || { cat "$name.log"; exit 1; }
    [ -f "${name%.lean}.olean" ]
done < "$here/public-providers.tsv"
while IFS= read -r name; do
    "$lean" -j1 -o "${name%.lean}.olean" "$name" > "$name.log" 2>&1 || { cat "$name.log"; exit 1; }
    [ -f "${name%.lean}.olean" ]
done < "$here/modules.txt"
python3 - <<'PY'
import pathlib, re
want = {
  "WassersteinQuarticEditedCost": {"actual_quartic_edit_cost"},
  "WassersteinQuarticLiminf": {"actual_quantitative_liminf"},
  "WassersteinQuarticLimit": {"actual_quantitative_limsup"},
  "WassersteinQuarticMain": {"actual_gaussian_quartic_baseline", "actual_iid_quantitative_quartic_gap"},
}
std = {"propext","Classical.choice","Quot.sound"}
for module, names in want.items():
    data = pathlib.Path(module+".lean.log").read_text()
    rows = re.findall(r"'HermiteGap\.([^']+)' depends on axioms:\s*\[([^\]]*)\]", data)
    if len(rows) != len(names) or {n for n,_ in rows} != names:
        raise SystemExit("Unexpected axiom audit rows: "+module)
    for name, axioms in rows:
        if set(re.split(r",\s*",axioms)) != std:
            raise SystemExit("Unexpected axioms for "+name)
        print("PASS HermiteGap."+name+": standard axioms only")
PY
