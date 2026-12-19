#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
packages=$(cd "${1:?Supply a pinned prepared .lake/packages directory}" && pwd)
wired=$(cd "${2:-../lean-wired-transfer-kernel}" && pwd)
vertex=$(cd "${3:-../lean-vanishing-root-resolvent}" && pwd)
lean_bin=${LEAN_BIN:-lean}
[[ "$("$lean_bin" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ "$(git -C "$packages/mathlib" rev-parse HEAD)" == f897ebcf72cd16f89ab4577d0c826cd14afaafc7 ]]
sha() { shasum -a 256 "$1" | awk '{print $1}'; }
[[ "$(sha "$wired/SHA256SUMS")" == 926a06864ef62692f829ef3817d33d9e5bab934783212fde95ab97d1ff96c254 ]]
[[ "$(sha "$wired/MODULES.txt")" == 45d8307968b5ced97f1331b8d3b6b63aa32bd4de9c0922805e3b331c6db12592 ]]
[[ "$(sha "$wired/lake-manifest.json")" == 08a3d2f6ff147f79b438875762f11df49a8ef29a467a354d3b9c15ed07f429b4 ]]
[[ "$(git hash-object "$vertex/WiredVanishingVertex.lean")" == f17d42e1f2c2182f128bf78c035c1440e9b7f505 ]]
(cd "$wired"; shasum -a 256 -s -c SHA256SUMS)
shasum -a 256 -s -c SHA256SUMS
python3 - "$packages" "$wired/lake-manifest.json" <<'PY'
import json, pathlib, subprocess, sys
root=pathlib.Path(sys.argv[1])
for pkg in json.load(open(sys.argv[2]))['packages']:
    path=root/pkg['name']
    if pkg['name']=='Cli' and not path.exists():
        continue
    got=subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'], text=True).strip()
    assert got==pkg['rev'], (path,got,pkg['rev'])
PY
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
paths=("$scratch")
for p in "$packages"/*; do
  p="$p/.lake/build/lib/lean"
  if [[ -d "$p" ]]; then paths+=("$p"); fi
done
export LEAN_PATH="$(IFS=:; echo "${paths[*]}")"
compile() {
  local base=$1 m=$2
  cp "$base/$m.lean" "$scratch/"
  (cd "$scratch"; "$lean_bin" -j1 -s65536 -o "$m.olean" "$m.lean")
}
while read -r m; do compile "$wired" "$m"; done < "$wired/MODULES.txt"
compile "$vertex" WiredVanishingVertex
while read -r m; do
  if [[ "$m" == MakJointPrimitive ]]; then
    compile "$src" "$m" | tee "$scratch/endpoint.log"
  else
    compile "$src" "$m"
  fi
done < "$src/MODULES.txt"
grep -Fx "'MakWindow.actual_joint_window_primitive_environment' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/endpoint.log"
