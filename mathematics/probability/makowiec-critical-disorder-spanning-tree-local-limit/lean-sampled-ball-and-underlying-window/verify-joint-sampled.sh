#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
packages=$(cd "${1:?Supply a pinned prepared .lake/packages directory}" && pwd)
joint=$(cd "${2:-../lean-joint-finite-labelled-window}" && pwd)
wired=$(cd "${3:-../lean-wired-transfer-kernel}" && pwd)
vertex=$(cd "${4:-../lean-vanishing-root-resolvent}" && pwd)
sampled=$(cd "${5:-../lean-unrestricted-sampled-ball}" && pwd)
lean_bin=${LEAN_BIN:-lean}
[[ "$("$lean_bin" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ "$(git -C "$packages/mathlib" rev-parse HEAD)" == f897ebcf72cd16f89ab4577d0c826cd14afaafc7 ]]
sha() { shasum -a 256 "$1" | awk '{print $1}'; }
[[ "$(sha "$wired/SHA256SUMS")" == 926a06864ef62692f829ef3817d33d9e5bab934783212fde95ab97d1ff96c254 ]]
[[ "$(sha "$wired/MODULES.txt")" == 45d8307968b5ced97f1331b8d3b6b63aa32bd4de9c0922805e3b331c6db12592 ]]
[[ "$(sha "$wired/lake-manifest.json")" == 08a3d2f6ff147f79b438875762f11df49a8ef29a467a354d3b9c15ed07f429b4 ]]
[[ "$(git hash-object "$vertex/WiredVanishingVertex.lean")" == f17d42e1f2c2182f128bf78c035c1440e9b7f505 ]]
(cd "$wired"; shasum -a 256 -s -c SHA256SUMS)
shasum -a 256 -s -c JOINT-SHA256SUMS
[[ "$(sha "$joint/SHA256SUMS")" == d366b265bc2f6158356625ea298da43b465266ea177b86777fa1efff376eef1b ]]
(cd "$joint"; shasum -a 256 -s -c SHA256SUMS)
[[ "$(sha "$sampled/SHA256SUMS")" == 79d68b5494c00f52d4ebeda5d0196375cbaf42ebe9fca312d557a9a7b64757dd ]]
(cd "$sampled"; shasum -a 256 -s -c SHA256SUMS)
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
while read -r m; do compile "$joint" "$m"; done < "$joint/MODULES.txt"
while read -r m; do compile "$sampled" "$m"; done < "$sampled/MODULES.txt"
while read -r m; do
  if [[ "$m" == MakJointSampledMain ]]; then
    compile "$src" "$m" | tee "$scratch/endpoint.log"
  else
    compile "$src" "$m"
  fi
done < "$src/JOINT-MODULES.txt"
for decl in actual_joint_sampled_ball_from_eq3 actual_joint_nested_label_mark_windows actual_full_sampled_ball_and_window; do
  grep -Fx "'MakWindow.$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" "$scratch/endpoint.log"
done
