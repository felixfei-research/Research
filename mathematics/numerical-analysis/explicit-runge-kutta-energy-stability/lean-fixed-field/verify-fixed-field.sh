#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work="$PWD"
base="${RK_BASELINE_DIR:-$work/../lean-uniform-certificate}"
base="$(cd "$base" && pwd)"
packages="${RK_DEPENDENCY_DIR:-$base/.lake/packages}"
packs() {
  python3 - "$base/lake-manifest.json" "$packages" <<'PY'
import json, os, pathlib, subprocess, sys
manifest, packages = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
paths = []
for p in json.loads(manifest.read_text())["packages"]:
    root = packages / p["name"]
    if subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip() != p["rev"]:
        raise SystemExit("Incorrect checkout: "+p["name"])
    if subprocess.check_output(["git","-C",str(root),"status","--porcelain","--untracked-files=all"],text=True):
        raise SystemExit("Dirty dependency: "+p["name"])
    cache = root / ".lake/build/lib/lean"
    if not cache.is_dir():
        raise SystemExit("Missing compiled dependency: "+p["name"])
    paths.append(str(cache.resolve()))
print(os.pathsep.join(paths))
PY
}
inputs() {
  test "$(lean --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
  test "$(git hash-object "$base/RKUniform.lean")" = 7e409f338857ecb1b485c2d82f25270ceefb23fb
  test "$(git hash-object "$base/RKSharpInterpolation.lean")" = cba0f99906c7ace8e58ef2c4adc90a5f29b6cfe3
  test "$(git hash-object "$base/RKStrictGram.lean")" = 5fa687a1980d483a52ebfbf5d8e1da65cd5483b9
  test "$(git hash-object "$base/RKGramDual.lean")" = 49cb5cee50a661e68ccbc7ead726e06f0502cfba
  test "$(git hash-object "$base/RKUniformNecessity.lean")" = bfeba00749bb8554fbcb5bf1b37ba6444696cb50
  test "$(git hash-object "$base/RKUniformOrderFiveCertificate.lean")" = 859b353eba6a074922e23aa0ee49fcd423cde2f8
  test "$(git hash-object "$base/RKChronologicalReduction.lean")" = 327405b1e06e65c20a872a4a651de1ec2d2ec605
  test "$(git hash-object "$base/lean-toolchain")" = c00a53503cc3cc776c290056ed21ce7e5d80b083
  test "$(git hash-object "$base/lake-manifest.json")" = 1efb3afad8b97dbb9416efb428b59be8ec1f9aa8
  test "$(git hash-object "$base/lakefile.toml")" = c7a06db5379cae4f5124df258d2cd62a6926e9cd
  test "$(git hash-object "$work/RKGroundReduction.lean")" = 99644af4771ff97ba6690cf08178a43118924a5e
  test "$(git hash-object "$work/RKAnchoredStrictGram.lean")" = 05ec47e9a2c15a9775fb79bea96244bbe81c8396
  test "$(git hash-object "$work/RKAnchoredGramCone.lean")" = 665f5ca5d052f3025fdd6f1214366836b2f520ff
  test "$(git hash-object "$work/RKGroundOrder.lean")" = fcbb4d095b7baed9ccb414cda84f7fe6ca875630
  test "$(git hash-object "$work/RKOptionalExactSlice.lean")" = f0f6782ee3f63196b51f527809033a41b01789e5
  test "$(git hash-object "$work/RKExactJointLevel.lean")" = a0184b3155c9eabcf15b7a4301b38bc8650d08f3
  test "$(git hash-object "$work/RKExactSeriesAssembly.lean")" = dcd882caade6ef7ceecd0eecd21e92f4a0a63454
  test "$(git hash-object "$work/RKGeometricTimeSeparation.lean")" = 7129190c050b98a75b35b4d7dde6c17ac1b8acb7
  test "$(git hash-object "$work/RKAnnularRecurrence.lean")" = df2a02d038eede9b43332d367a959e43c6134d71
  test "$(git hash-object "$work/RKExactSliceFamily.lean")" = 5c98b9e9c4dda5218f3c66a5083454e264dcfa78
  test "$(git hash-object "$work/RKExactSupportedLevel.lean")" = 6ad238cdfdc89bddad009aecfc1adff327b97fcb
  test "$(git hash-object "$work/RKAnchoredWitness.lean")" = 1d62eec0254a90bca2957cbafb2367c50a369810
  test "$(git hash-object "$work/RKFixedFieldTheorem.lean")" = 6fdfabf6f82d9f506aa21403ebccd08f055865f2
  test "$(git hash-object "$work/RKFixedFieldAudit.lean")" = 8e0ae59754fbc7c14581b5dfd6110678c4b1af77
}
inputs
paths="$(packs)"
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
export LEAN_PATH="$scratch:$paths"
(
  cd "$scratch"
  for m in RKUniform RKSharpInterpolation RKStrictGram RKGramDual RKUniformNecessity RKUniformOrderFiveCertificate RKChronologicalReduction; do
    lean --root="$base" -o "$scratch/$m.olean" "$base/$m.lean"
  done
  for m in RKGroundReduction RKAnchoredStrictGram RKAnchoredGramCone RKGroundOrder RKOptionalExactSlice RKExactJointLevel RKExactSeriesAssembly RKGeometricTimeSeparation RKAnnularRecurrence RKExactSliceFamily RKExactSupportedLevel RKAnchoredWitness RKFixedFieldTheorem RKFixedFieldAudit; do
    if [ "$m" = RKFixedFieldAudit ]; then
      lean --root="$work" -o "$scratch/$m.olean" "$work/$m.lean" >"$scratch/audit.txt"
    else
      lean --root="$work" -o "$scratch/$m.olean" "$work/$m.lean"
    fi
  done
)
cat "$scratch/audit.txt"
python3 - "$scratch/audit.txt" <<'PY'
import pathlib, re, sys
expected = ["RKUniform.classical_five_one_fixed_semibounded_field","RKUniform.construct_one_supported_anchored_RK_level","RKUniform.anchored_order_forces_concrete_witness_directions","RKUniform.glue_nested_supported_RK_levels","RKUniform.glue_exact_step_samples_into_one_field","RKExactExtension.build_supported_level_from_exact_slices","RKExactExtension.exact_slices_at_all_stage_times","RKUniform.exists_strict_anchored_instability_data","RKExactExtension.geometric_nodes_cross_window"]
out = pathlib.Path(sys.argv[1]).read_text()
rows = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]$",out,re.M)
for name in expected:
    hits = [rhs for key,rhs in rows if key == name]
    if len(hits)!=1 or not (set(re.split(r"\s*,\s*",hits[0].strip())) <= {"propext","Classical.choice","Quot.sound"}):
        raise SystemExit("Missing or nonstandard theorem audit: "+name)
PY
inputs
test "$(packs)" = "$paths"
