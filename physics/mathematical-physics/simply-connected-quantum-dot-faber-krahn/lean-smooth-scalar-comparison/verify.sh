#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]] || { echo "Usage: $0 /path/to/.lake/packages" >&2; exit 2; }
root="$(cd -- "$(dirname -- "$0")" && pwd -P)"
deps="$(cd -- "$1" && pwd -P)"
base="$(cd -- "${QUANTUM_DOT_CONTINUATION_DIR:-$root/../lean-scalar-nonvanishing}" && pwd -P)"
[[ "$(git hash-object "$base/QuantumDotContinuation.lean")" == 514f500b3d784b2d22c6fe4d55d87bed205c36ae ]]
lean="${LEAN_BIN:-lean}"
lean="$(command -v -- "$lean")"
[[ "$("$lean" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ "$(git hash-object "$root/QuantumDotSphere.lean")" == b092b1534dfba5c176aaab7c9e27a94c4f0e69bf ]]
[[ "$(git hash-object "$root/VerifyQuantumDotSphere.lean")" == e44c9101533871d3ebb871c2bc6988dd76ea7433 ]]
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
cp -- "$root/QuantumDotSphere.lean" "$root/VerifyQuantumDotSphere.lean" "$out/"
cp -- "$base/QuantumDotContinuation.lean" "$out/"
cd -- "$out"
export LEAN_PATH="$out:$(IFS=:; echo "${libs[*]}")"
"$lean" -j1 -s65536 -o QuantumDotContinuation.olean QuantumDotContinuation.lean
"$lean" -j1 -s65536 -o QuantumDotSphere.olean QuantumDotSphere.lean
"$lean" -j1 -s65536 VerifyQuantumDotSphere.lean | tee audit.log
LC_ALL=C tr '\n' ' ' < audit.log | LC_ALL=C tr -s ' ' > audit.flat
for thm in physical_sphere_energy boundary_azimuth_winding disk_quotient_from_radial_robin disk_order_and_equality smooth_domain_comparison_from_actual_mode smooth_scalar_faber_krahn_comparison; do
  expected="'QuantumDotSphere.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]"
  grep -Fq "$expected" audit.flat
  printf '%s\n' "$expected"
done
