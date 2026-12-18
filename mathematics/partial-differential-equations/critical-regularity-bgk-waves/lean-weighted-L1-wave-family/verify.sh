#!/usr/bin/env bash
set -euo pipefail
provider="$(cd "${1:?Supply exact public BGK prescribed-period directory}" && pwd -P)"
deps="$(cd "${2:?Supply prepared official .lake/packages}" && pwd -P)"
cd "$(dirname "$0")"
LEAN_BIN="${LEAN_BIN:-lean}"
test "$("$LEAN_BIN" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
check_inputs() {
  shasum -a 256 -c SHA256SUMS
  python3 - "$provider" "$deps" <<'PY'
import hashlib, json, pathlib, stat, subprocess, sys
provider, deps = map(pathlib.Path, sys.argv[1:])
entries = [line.split("\t") for line in pathlib.Path("PROVIDER.tsv").read_text().splitlines()]
assert len(entries) == 22 and len({name for _, _, name in entries}) == 22
for mode, sha, name in entries:
    assert pathlib.Path(name).name == name
    path = provider / name
    assert path.is_file() and not path.is_symlink()
    assert stat.S_IMODE(path.stat().st_mode) == int(mode[-3:], 8), name
    data = path.read_bytes()
    assert hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() == sha, name
packages = json.loads((provider / "lake-manifest.json").read_text())["packages"]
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
  (cd "$provider"; "$LEAN_BIN" -j1 -s65536 -o "$out/$mod.olean" "$mod.lean")
done < "$provider/BUILD-ORDER.txt"
for mod in BGKSmallPeriodLimit BGKControlledOrbit BGKProfileConvergence BGKActualFamily; do
  "$LEAN_BIN" -j1 -s65536 -o "$out/$mod.olean" "$mod.lean"
done
"$LEAN_BIN" -j1 -s65536 VerifyBGKFamily.lean | tee "$out/audit"
python3 - "$out/audit" <<'PY2'
import pathlib,re,sys
a=re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",pathlib.Path(sys.argv[1]).read_text())
assert len(a)==1 and a[0][0]=="BGKEnergyOrbit.actual_weighted_L1_wave_family",a
assert [p.strip() for p in a[0][1].split(",")]==["propext","Classical.choice","Quot.sound"],a
PY2
check_inputs
