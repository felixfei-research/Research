#!/usr/bin/env bash
set -euo pipefail
pin=6c33c4e75b5d9082c5b6b017cc29bfeb79809152
root=$(realpath "${1:?Supply a checkout of the pinned public repository}")
mode=${2:-}
[[ $# -le 2 && ( -z "$mode" || "$mode" = --prepare-lake ) ]]
here=$(cd "$(dirname "$0")" && pwd)
prefix=physics/mathematical-physics/signed-tfim-spectral-width-quantum-gap/lean
mods=(WeakProjection DoubleBallExterior GaussianBallConvolution GaussianOffDiagonalLimit GaussianWeightContraction GaussianProjectionAssembly GaussianUniformEnergy GaussianMatrixEnergy GaussianMatrixLimit LocalCompactDerivative PhysicalCenter OffDiagonalWidthTransfer PhysicalWidth Gap)
[[ "$(git -C "$root" rev-parse HEAD)" = "$pin" ]]
[[ -z "$(git -C "$root" status --porcelain --untracked-files=no -- "$prefix")" ]]
[[ "$(lean --short-version)" = 4.24.0 ]]
[[ "$(lean --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
(cd "$here"; sha256sum -c SHA256SUMS)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git -C "$root" archive "$pin" -- "$prefix" | tar -x -C "$tmp"
src="$tmp/$prefix"
build="$tmp/build"
mkdir "$build"
for path in "$src"/*.lean "$src"/{lakefile.toml,lake-manifest.json,lean-toolchain}; do
  [[ -f "$path" && ! -L "$path" ]]
  cp "$path" "$build/"
done
cmp "$here/lean-toolchain" "$build/lean-toolchain"
for suffix in "${mods[@]}"; do
  path="$here/TFIMDipole$suffix.lean"
  [[ -f "$path" && ! -L "$path" ]]
  cp "$path" "$build/"
done
{
  printf '\n[[lean_lib]]\nname = "TFIMDipoleGapReplay"\nroots = ['
  sep=
  for suffix in "${mods[@]}"; do
    printf '%s"TFIMDipole%s"' "$sep" "$suffix"
    sep=', '
  done
  printf ']\n'
} >> "$build/lakefile.toml"
cmp "$src/lake-manifest.json" "$build/lake-manifest.json"
if [[ "$mode" = --prepare-lake ]]; then
  trap - EXIT
  printf '%s\n' "$build"
  exit 0
fi
base=$(realpath "${TFIM_BASE_PROJECT:-$root/$prefix}")
cache=$(realpath "${TFIM_CACHE_PROJECT:-$base}")
for path in "$src"/*.lean "$src"/{lakefile.toml,lake-manifest.json,lean-toolchain}; do
  cmp "$path" "$base/${path##*/}"
done
base_lib="$base/.lake/build/lib/lean"
[[ -f "$base_lib/TFIMFullGap.olean" ]]
export TFIM_REPLAY_SEARCH="$base_lib"
TFIM_REPLAY_SEARCH+=$(python3 - "$src/lake-manifest.json" "$cache" <<'PY'
import json, pathlib, subprocess, sys
manifest = json.loads(pathlib.Path(sys.argv[1]).read_text())
packages = pathlib.Path(sys.argv[2]) / manifest["packagesDir"]
search = []
for row in manifest["packages"]:
    path = packages / row["name"]
    result = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
    if result != row["rev"]:
        sys.exit(f"Wrong dependency commit for {row['name']}: {result}")
    subprocess.run(["git", "-C", str(path), "diff", "--quiet", "HEAD", "--"], check=True)
    artifacts = path / ".lake/build/lib/lean"
    if not artifacts.is_dir():
        sys.exit(f"No prebuilt artifacts for {row['name']}")
    search.append(str(artifacts.resolve()))
print(":" + ":".join(search))
PY
)
cd "$build"
export LEAN_PATH="$build:$TFIM_REPLAY_SEARCH"
for suffix in "${mods[@]}"; do
  module=TFIMDipole$suffix
  lean -j1 -s65536 -o "$module.olean" "$module.lean" | tee "$module.log"
done
for endpoint in physicalDipole_bounds_R_cubed effectiveDipole_operator_norm_R_cubed effectiveDipole_signed_highField_gap; do
  grep -Fhx "'SignedTFIM.$endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]" TFIMDipole*.log >/dev/null
done
