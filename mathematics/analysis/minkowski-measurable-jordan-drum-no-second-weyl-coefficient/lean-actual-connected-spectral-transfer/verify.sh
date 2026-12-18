#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
packages="$(cd "${1:?supply prepared .lake/packages}" && pwd)"
public="$(cd "${2:?supply official public Research checkout}" && pwd)"
pin=1a19a0310db02b09ef556501a8b45fceba41081f
[[ "$(lean --short-version)" == 4.24.0 ]]
[[ "$(lean --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
git -C "$public" cat-file -e "$pin^{commit}"
python3 - "$packages" <<'PY'
import json,pathlib,subprocess,sys
base=pathlib.Path(sys.argv[1])
for pkg in json.load(open('lake-manifest.json'))['packages']:
 p=base/pkg['name']
 assert subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()==pkg['rev'],p
PY
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
out="$(mktemp -d "${TMPDIR:-/tmp}/endo-connected.XXXXXX")"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$(find -L "$packages" -type d -path '*/build/lib/lean' -print | paste -sd: -)"
while IFS=$'\t' read -r kind sha rel; do
  name="${rel##*/}"
  [[ ! -e "$out/$name" && "$name" == *.lean ]]
  case "$kind" in
    provider)
      [[ "$(git -C "$public" ls-tree "$pin" -- "$rel" | cut -d' ' -f1)" == 100644 ]]
      git -C "$public" show "$pin:$rel" > "$out/$name" ;;
    local)
      [[ "$rel" == "$name" && -f "$src/$name" && ! -L "$src/$name" ]]
      cp "$src/$name" "$out/$name" ;;
    *) exit 1;;
  esac
  [[ "$(git hash-object "$out/$name")" == "$sha" ]]
  (cd "$out"; lean -j1 -s65536 -o "${name%.lean}.olean" "$name") > "$out/$name.log" 2>&1 || {
    cat "$out/$name.log"
    exit 1
  }
done < MODULES.tsv
audit() {
  local file="$1" theorem="$2" actual
  actual="$(awk -v start="'$theorem' depends on axioms:" 'index($0,start)==1 {capture=1} capture {print;if(index($0,"]"))exit}' "$out/$file.lean.log" | tr '\n' ' ' | sed -E 's/ +/ /g;s/ $//')"
  [[ "$actual" == "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" ]]
  printf '%s\n' "$actual"
}
audit EndoConnectedAreaEndpoint EndoConnected.physical_dirichlet_oscillation_with_area
audit EndoTileVolume EndoConnected.actual_connected_area
audit EndoTilePartition EndoConnected.tileOpen_pairwise
audit EndoPhysicalConnected EndoConnected.physical_printed_connected_dirichlet_oscillation
audit EndoConnectedSpectrum EndoConnected.connected_spectral_limit
audit EndoDirichletGraph EndoConnected.actual_cut_core_extension
if grep -q 'sorryAx' "$out"/EndoPhysicalConnected.lean.log "$out"/EndoConnectedSpectrum.lean.log "$out"/EndoDirichletGraph.lean.log; then exit 1; fi
