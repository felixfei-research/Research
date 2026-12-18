#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]] || { echo "Usage: $0 /path/to/.lake/packages" >&2; exit 2; }
root="$(cd -- "$(dirname -- "$0")" && pwd -P)"
deps="$(cd -- "$1" && pwd -P)"
trace="$(cd -- "${DIPOLE_TRACE_DIR:-$root/../lean}" && pwd -P)"
response="$(cd -- "${DIPOLE_RESPONSE_DIR:-$root/../lean-ellipsoid-response}" && pwd -P)"
[[ "$(git hash-object "$trace/EllipsoidTrace.lean")" == d6c8bbf3f6002e37681a4fd392d054a6f56984b5 ]]
[[ "$(git hash-object "$response/InternalField.lean")" == 0083b1e6482d160729f6c8d5e63fa167bf709ecd ]]
[[ "$(git hash-object "$response/EllipsoidResponse.lean")" == d10d8507f5bdbcc3c37b4000796e5f49f610ea02 ]]
lean="${LEAN_BIN:-lean}"
lean="$(command -v -- "$lean")"
[[ "$("$lean" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ "$(git hash-object "$root/SpheroidShape.lean")" == d55875573e6e68e98273fad5555a10c8352ff53b ]]
[[ "$(git hash-object "$root/VerifySpheroidShape.lean")" == 2e6f7694f4cd50f9308ca12f3b1dcde155102fce ]]
[[ "$(git hash-object "$root/DEPENDENCIES.txt")" == df3dfaa18f405d7b364b2d17c539a51f9c5c57b8 ]]
[[ "$(git hash-object "$root/lean-toolchain")" == c00a53503cc3cc776c290056ed21ce7e5d80b083 ]]
libs=()
while read -r name rev; do
  p="$deps/$name"
  [[ "$(git -C "$p" rev-parse HEAD)" == "$rev" ]]
  git -C "$p" diff --quiet HEAD --
  if test -d "$p/.lake/build/lib/lean"; then
    libs+=("$p/.lake/build/lib/lean")
  elif [[ "$name" != Cli ]]; then
    echo "Prepared artifacts missing for $name" >&2
    exit 1
  fi
done < "$root/DEPENDENCIES.txt"
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
cp -- "$root/SpheroidShape.lean" "$root/VerifySpheroidShape.lean" "$out/"
cp -- "$trace/EllipsoidTrace.lean" "$response/InternalField.lean" "$response/EllipsoidResponse.lean" "$out/"
cd -- "$out"
export LEAN_PATH="$out:$(IFS=:; echo "${libs[*]}")"
"$lean" -j1 -s65536 -o EllipsoidTrace.olean EllipsoidTrace.lean
"$lean" -j1 -s65536 -o InternalField.olean InternalField.lean
"$lean" -j1 -s65536 -o EllipsoidResponse.olean EllipsoidResponse.lean
"$lean" -j1 -s65536 -o SpheroidShape.olean SpheroidShape.lean
"$lean" -j1 -s65536 VerifySpheroidShape.lean | tee audit.log
for thm in axial_eq_ratio actual_transverse_eq actual_axial_needle_fixed_radius actual_reduced_spheroid_shape_dependence; do
  grep -Fx "'DipoleSpheroid.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
done
