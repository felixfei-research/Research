#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
packages="$(cd "${1:?supply prepared .lake/packages}" && pwd)"
provider="$(cd "${2:?supply pinned official lean-positive-pair-obstruction folder}" && pwd)"
annular="$(cd "${3:?supply pinned official lean folder}" && pwd)"
[[ "$(lean --short-version)" == 4.24.0 ]]
[[ "$(lean --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
python3 - "$packages" "$provider" "$annular" <<'PY'
import hashlib,json,pathlib,re,subprocess,sys
packages,provider,annular=map(pathlib.Path,sys.argv[1:])
for d in json.load(open('lake-manifest.json'))['packages']:
    q=packages/d['name']
    assert subprocess.check_output(['git','-C',str(q),'rev-parse','HEAD'],text=True).strip()==d['rev'],q
for row in open('providers.tsv'):
    name,expected=row.rstrip('\n').split('\t')
    assert re.fullmatch(r'(?:Mueller[A-Za-z]+|AnnularDominance)',name)
    p=(annular if name=='AnnularDominance' else provider)/(name+'.lean')
    raw=p.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==expected,p
PY
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
work="$(mktemp -d "${TMPDIR:-/tmp}/mueller-martingale.XXXXXX")"
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:$(find -L "$packages" -type d -path '*/build/lib/lean' -print | paste -sd: -)"
while IFS=$'\t' read -r module hash; do
  if [[ "$module" == AnnularDominance ]]; then src="$annular"; else src="$provider"; fi
  cp "$src/$module.lean" "$work/"
  (cd "$work"; lean -j1 -D Elab.async=false -o "$module.olean" "$module.lean") 2>&1 | tee -a "$work/check.log"
done < providers.tsv
while IFS= read -r module; do
  [[ "$module" =~ ^Mueller[A-Za-z]+$ ]]
  lean -j1 -D Elab.async=false -o "$work/$module.olean" "$module.lean" 2>&1 | tee -a "$work/check.log"
done < replay-order.txt
python3 - "$work/check.log" <<'PY'
import re,sys
log=open(sys.argv[1]).read()
assert 'sorryAx' not in log and not re.search(r'\berror(?:\b|\()',log)
found=dict(re.findall(r"'(MuellerMartingale\.[^']+)' depends on axioms:\s*\[([^\]]*)\]",log))
for leaf in ('actual_martingale_nonexistence_of_classical_inputs',
             'weak_pair_from_actual_martingale','weak_pair_from_actual_martingale_law',
             'normalized_martingale_tensor_bind_equation','normalized_martingale_tensor_evolution',
             'actual_normalized_compact_masses','stochastic_tensor_integrability_from_cutoff',
             'unrestricted_test_equation_of_tensor_tests','actual_pair_laplacian_normalized',
             'physical_singular_coordinate_readout'):
    assert 'MuellerMartingale.'+leaf in found,leaf
for name,row in found.items():
    assert {a.strip() for a in row.split(',')} <= {'propext','Classical.choice','Quot.sound'},name
print(f'{len(found)} explicit new audits use only the standard axioms.')
PY
