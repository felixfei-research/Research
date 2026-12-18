#!/usr/bin/env bash
set -euo pipefail
provider="$(cd "${1:?Supply exact public Theorem 1 directory}" && pwd -P)"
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
assert len(entries) == 25 and len({name for _, _, name in entries}) == 25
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
for mod in CompactContact ContactVariance JungFinite JungGeometry SimplexRadius SimplexConstruction SimplexIndependent DiameterCorollary ReuleauxVertex ReuleauxCones ReuleauxWidth ReuleauxUniqueness ReuleauxDomain ReuleauxCongruence ReuleauxCorollary; do
  "$LEAN_BIN" -j1 -s65536 -o "$out/$mod.olean" "$mod.lean"
done
"$LEAN_BIN" -j1 -s65536 VerifyReuleaux.lean | tee "$out/audit"
python3 - "$out/audit" <<'PY'
import pathlib,re,sys
a=re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",pathlib.Path(sys.argv[1]).read_text())
expected={"TruncatedCircumradius.diameter_lower_and_equality",
          "TruncatedCircumradius.diameter_minimum_attained",
          "TruncatedCircumradius.widthWitness_iff_support_sum",
          "TruncatedCircumradius.reuleaux_open_is_minimizer",
          "TruncatedCircumradius.planar_constantWidth_minimizer_iff",
          "TruncatedCircumradius.planar_reuleaux_unique_up_to_congruence"}
assert len(a)==6 and {k for k,_ in a}==expected,a
for _,v in a:
    assert [p.strip() for p in v.split(",")]==["propext","Classical.choice","Quot.sound"],a
PY
check_inputs
