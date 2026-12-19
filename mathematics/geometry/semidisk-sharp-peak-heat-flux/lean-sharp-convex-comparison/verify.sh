#!/usr/bin/env bash
set -euo pipefail
export GIT_OPTIONAL_LOCKS=0
cd "$(dirname "$0")"
src="$PWD"
packages="$(cd "${1:?supply prepared .lake/packages}" && pwd)"
pin=0308af0aa4829e14cf79c07c4522e9d3878f53e0
repo="${2:-}"
if [[ -n "$repo" ]]; then repo="$(cd "$repo" && pwd)"; git -C "$repo" cat-file -e "$pin^{commit}"; fi
[[ "$(lean --short-version)" == 4.24.0 ]]
[[ "$(lean --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
python3 - "$packages" <<'PY'
import json,pathlib,subprocess,sys
base=pathlib.Path(sys.argv[1])
for pkg in json.load(open('lake-manifest.json'))['packages']:
    p=base/pkg['name']
    assert subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()==pkg['rev'],p
    assert not subprocess.check_output(['git','-C',str(p),'status','--porcelain','--untracked-files=no'],text=True).strip(),p
PY
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
out="$(mktemp -d "${TMPDIR:-/tmp}/semidisk-sharp.XXXXXX")"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$(find -L "$packages" -type d -path '*/build/lib/lean' -print | paste -sd: -)"
while IFS=$'\t' read -r kind sha rel; do
  name="${rel##*/}"
  [[ "$name" =~ ^[A-Za-z0-9]+\.lean$ && ! -e "$out/$name" ]]
  case "$kind" in
    provider)
      if [[ -n "$repo" ]]; then
        [[ "$(git -C "$repo" ls-tree "$pin" -- "$rel" | cut -d' ' -f1)" == 100644 ]]
        git -C "$repo" show "$pin:$rel" > "$out/$name"
      else
        curl -fsS --retry 2 "https://raw.githubusercontent.com/felixfei-research/Research/$pin/$rel" -o "$out/$name"
      fi ;;
    local)
      [[ "$rel" == "$name" && -f "$src/$name" && ! -L "$src/$name" ]]
      cp "$src/$name" "$out/$name" ;;
    *) exit 1 ;;
  esac
  [[ "$(git hash-object "$out/$name")" == "$sha" ]]
  (cd "$out"; lean -j1 -D Elab.async=false -o "${name%.lean}.olean" "$name") > "$out/$name.log" 2>&1 || {
    cat "$out/$name.log"
    exit 1
  }
  printf '%s checked\n' "$name"
done < MODULES.tsv
if grep -Eq "sorryAx|declaration uses 'sorry'" "$out"/*.log; then exit 1; fi
python3 - "$out/VerifySemidiskSharp.lean.log" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
want=re.findall(r'^#print axioms ([A-Za-z0-9_.]+)$',open('VerifySemidiskSharp.lean').read(),re.M)
assert len(want)==13
for t in want:
    match=re.search(r"^'"+re.escape(t)+r"' depends on axioms: \[([^\]]+)\]",s,re.M)
    assert match,(t,s)
    axioms=[i.strip() for i in match.group(1).split(',')]
    assert axioms==['propext','Classical.choice','Quot.sound'],(t,axioms)
    print(t,':',', '.join(axioms))
PY
