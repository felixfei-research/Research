#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work="$PWD"
test "$(lean --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
test "$(git hash-object RKUniform.lean)" = 7e409f338857ecb1b485c2d82f25270ceefb23fb
test "$(git hash-object lake-manifest.json)" = 1efb3afad8b97dbb9416efb428b59be8ec1f9aa8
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
  for m in RKSharpInterpolation RKStrictGram RKGramDual RKUniformNecessity; do
    lean --root="$work" -o "$scratch/$m.olean" "$work/$m.lean"
  done
)"
printf '%s\n' "$audit"
printf '%s\n' "$audit" | python3 -c '
import re,sys
data=sys.stdin.read()
names={"RKUniform.exact_uniform_criterion_for_reduced","RKUniform.fixed_step_counterexample_of_strict_gram","RKUniform.strict_stage_witness_existing","RKUniform.strict_gram_vectors_grow_actual_step","RKUniform.certificate_from_nonnegative_gram","RKExactExtension.smooth_semibounded_time_samples"}
rows=re.findall(r"^\x27([^\x27]+)\x27 depends on axioms:\s*\[([^\]]*)\]$",data,re.M)
for name in names:
    matches=[rhs for key,rhs in rows if name==key]
    if len(matches)!=1 or not set(re.split(r"\s*,\s*",matches[0])) <= {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("Missing or nonstandard theorem audit: "+name)
'
test "$(lean --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
test "$(git hash-object RKUniform.lean)" = 7e409f338857ecb1b485c2d82f25270ceefb23fb
test "$(git hash-object lake-manifest.json)" = 1efb3afad8b97dbb9416efb428b59be8ec1f9aa8
test "$(deps)" = "$paths"
