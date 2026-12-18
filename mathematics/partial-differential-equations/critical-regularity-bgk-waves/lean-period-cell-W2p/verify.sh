#!/usr/bin/env bash
set -euo pipefail
base="$(cd "${1:?Supply exact prescribed-period directory}" && pwd -P)"
family="$(cd "${2:?Supply exact weighted L1 family directory}" && pwd -P)"
deps="$(cd "${3:?Supply prepared official .lake/packages}" && pwd -P)"
cd "$(dirname "$0")"
LEAN_BIN="${LEAN_BIN:-lean}"
test "$("$LEAN_BIN" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
check_inputs() {
  shasum -a 256 -c SHA256SUMS
  python3 - "$base" "$family" "$deps" <<'PY'
import hashlib, json, pathlib, stat, subprocess, sys
base, family, deps = map(pathlib.Path, sys.argv[1:])
entries = [line.split("\t") for line in pathlib.Path("PROVIDERS.tsv").read_text().splitlines()]
assert len(entries)==31 and len({(r,name) for r,_,_,name in entries})==31
assert sum(r=="base" for r,_,_,_ in entries)==22
assert sum(r=="family" for r,_,_,_ in entries)==9
for role, mode, sha, name in entries:
    assert pathlib.Path(name).name == name
    path = {"base":base,"family":family}[role] / name
    assert path.is_file() and not path.is_symlink()
    assert stat.S_IMODE(path.stat().st_mode) == int(mode[-3:], 8), name
    data = path.read_bytes()
    assert hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() == sha, name
packages = json.loads((base / "lake-manifest.json").read_text())["packages"]
assert len(packages) == 9
for pkg in packages:
    def git(*args):
        return subprocess.check_output(["git","-C",str(deps/pkg["name"]),*args], text=True).strip()
    assert git("rev-parse","HEAD") == pkg["rev"], pkg["name"]
    assert not git("status","--porcelain","--untracked-files=no"), pkg["name"]
PY
}
check_inputs
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out$(for d in "$deps"/*; do printf ':%s' "$d/.lake/build/lib/lean"; done)"
while IFS= read -r mod; do
  (cd "$base"; "$LEAN_BIN" -j1 -s65536 -o "$out/$mod.olean" "$mod.lean")
done < "$base/BUILD-ORDER.txt"
for mod in BGKSmallPeriodLimit BGKControlledOrbit BGKProfileConvergence BGKActualFamily; do
  (cd "$family"; "$LEAN_BIN" -j1 -s65536 -o "$out/$mod.olean" "$mod.lean")
done
for mod in BGKBranchSecond BGKActualJets BGKJetBounds BGKJetPointwise BGKRescaledJets BGKModelEnvelope BGKJetLp BGKJointHigher BGKWSmallFamily BGKCellSobolev BGKSobolevEndpoint; do
  "$LEAN_BIN" -j1 -s65536 -o "$out/$mod.olean" "$mod.lean"
done
"$LEAN_BIN" -j1 -s65536 VerifyBGKSobolev.lean | tee "$out/audit"
python3 - "$out/audit" <<'PY2'
import pathlib,re,sys
a=re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",pathlib.Path(sys.argv[1]).read_text())
expect={"BGKEnergyOrbit.actual_rescaled_jets","BGKEnergyOrbit.actual_BGK_W2p_period_cell"}
assert len(a)==2 and {k for k,_ in a}==expect,a
for _,v in a:
    assert [p.strip() for p in v.split(",")]==["propext","Classical.choice","Quot.sound"],a
PY2
check_inputs
