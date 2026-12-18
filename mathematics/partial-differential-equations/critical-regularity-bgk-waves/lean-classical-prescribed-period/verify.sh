#!/usr/bin/env bash
set -euo pipefail
deps="$(cd "${1:?Supply prepared official .lake/packages}" && pwd -P)"
cd "$(dirname "$0")"
lean_bin="${LEAN_BIN:-lean}"
test "$("$lean_bin" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
check_inputs() {
  shasum -a 256 -c SHA256SUMS
  python3 - "$deps" <<'PY'
import json,pathlib,subprocess,sys
deps=pathlib.Path(sys.argv[1])
p=json.loads(pathlib.Path("lake-manifest.json").read_text())["packages"]
assert len(p)==9 and len({x["name"] for x in p})==9
for item in p:
    def git(*args):
        return subprocess.check_output(["git","-C",str(deps/item["name"]),*args],text=True).strip()
    assert git("rev-parse","HEAD")==item["rev"],item["name"]
    assert not git("status","--porcelain","--untracked-files=no"),item["name"]
PY
}
check_inputs
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out$(for d in "$deps"/*; do printf ':%s' "$d/.lake/build/lib/lean"; done)"
while IFS= read -r mod; do
  "$lean_bin" -j1 -s65536 -o "$out/$mod.olean" "$mod.lean"
done < BUILD-ORDER.txt
"$lean_bin" -j1 -s65536 VerifyBGK.lean | tee "$out/audit"
python3 - "$out/audit" <<'PY'
import pathlib,re,sys
a=re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",pathlib.Path(sys.argv[1]).read_text())
expected={"BGKEnergyOrbit.dielectric_response","BGKEnergyOrbit.small_actual_oscillation","BGKEnergyOrbit.flattened_Schwartz_classical_BGK"}
assert len(a)==3 and {k for k,_ in a}==expected,a
for _,v in a:
    assert [x.strip() for x in v.split(",")]==["propext","Classical.choice","Quot.sound"],a
PY
check_inputs
