#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work="$PWD"
inputs() {
  test "$(git hash-object lean-toolchain)" = c00a53503cc3cc776c290056ed21ce7e5d80b083
  test "$(git hash-object lake-manifest.json)" = 1efb3afad8b97dbb9416efb428b59be8ec1f9aa8
  test "$(git hash-object lakefile.toml)" = c7a06db5379cae4f5124df258d2cd62a6926e9cd
  test "$(git hash-object RKUniform.lean)" = 7e409f338857ecb1b485c2d82f25270ceefb23fb
  test "$(git hash-object RKSharpInterpolation.lean)" = cba0f99906c7ace8e58ef2c4adc90a5f29b6cfe3
  test "$(git hash-object RKStrictGram.lean)" = 5fa687a1980d483a52ebfbf5d8e1da65cd5483b9
  test "$(git hash-object RKGramDual.lean)" = 49cb5cee50a661e68ccbc7ead726e06f0502cfba
  test "$(git hash-object RKUniformNecessity.lean)" = bfeba00749bb8554fbcb5bf1b37ba6444696cb50
  test "$(git hash-object RKUniformOrderFiveCertificate.lean)" = 859b353eba6a074922e23aa0ee49fcd423cde2f8
  test "$(git hash-object RKChronologicalReduction.lean)" = 327405b1e06e65c20a872a4a651de1ec2d2ec605
}
test "$(lean --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
inputs
deps() {
  python3 - <<'PY'
import json,os,pathlib,subprocess
data = json.loads(pathlib.Path("lake-manifest.json").read_text())
out = []
for p in data["packages"]:
    root = pathlib.Path(data["packagesDir"]) / p["name"]
    actual = subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()
    if actual != p["rev"]:
        raise SystemExit(f"Incorrect checkout: {p['name']}")
    if subprocess.check_output(["git","-C",str(root),"status","--porcelain","--untracked-files=all"],text=True):
        raise SystemExit(f"Modified checkout: {p['name']}")
    cache = root / ".lake/build/lib/lean"
    if not cache.is_dir():
        raise SystemExit(f"Missing compiled dependency: {p['name']}")
    out.append(str(cache.resolve()))
print(os.pathsep.join(out))
PY
}
paths="$(deps)"
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
export LEAN_PATH="$scratch:$paths"
(cd "$scratch"; lean --root="$work" -o "$scratch/RKUniform.olean" "$work/RKUniform.lean")
audit="$(
  cd "$scratch"
  for m in RKSharpInterpolation RKStrictGram RKGramDual RKUniformNecessity RKUniformOrderFiveCertificate RKChronologicalReduction; do
    lean --root="$work" -o "$scratch/$m.olean" "$work/$m.lean"
  done
)"
printf '%s\n' "$audit"
printf '%s\n' "$audit" | python3 -c '
import re,sys
data=sys.stdin.read()
names={"RKUniform.mergeOne_stages","RKUniform.mergeOne_step","RKUniform.exists_reduced_same_step","RKUniform.exact_uniform_criterion_all_tableaux","RKUniform.no_uniform_method_of_classical_order_five","RKUniform.exact_uniform_criterion_for_reduced","RKUniform.no_classical_order_five_uniform_certificate"}
rows=re.findall(r"^\x27([^\x27]+)\x27 depends on axioms:\s*\[([^\]]*)\]$",data,re.M)
for name in names:
    matches=[rhs for key,rhs in rows if name==key]
    if len(matches)!=1 or not set(re.split(r"\s*,\s*",matches[0])) <= {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("Missing or nonstandard theorem audit: "+name)
'
test "$(lean --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
inputs
test "$(deps)" = "$paths"
