#!/usr/bin/env bash
set -euo pipefail
packages="$(cd "${1:?Usage: bash verify.sh /path/to/.lake/packages [manuscript-root]}" && pwd -P)"
cd "$(dirname "$0")"
provider="$(cd "${2:-..}" && pwd -P)"
source_dir="$PWD"
lean_bin="${LEAN_BIN:-lean}"
[[ "$("$lean_bin" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
if command -v sha256sum >/dev/null; then sha256sum --quiet -c SHA256SUMS; else shasum -a 256 -s -c SHA256SUMS; fi
while IFS=$'\t' read -r sha file; do
    [[ "$(git hash-object -- "$provider/$file")" == "$sha" ]]
done <PROVIDERS.tsv
deps="$(python3 - "$provider/lean/lake-manifest.json" "$packages" <<'PY'
import json, pathlib, os, subprocess, sys
root=pathlib.Path(sys.argv[2])
libraries=[]
for package in json.load(open(sys.argv[1]))["packages"]:
    path=root/package["name"]
    if package["name"]=="Cli" and not path.exists():
        continue
    actual=subprocess.check_output(["git","-C",str(path),"rev-parse","HEAD"],text=True).strip()
    assert actual==package["rev"],(path,actual,package["rev"])
    p=path/".lake/build/lib/lean"
    if p.is_dir(): libraries.append(str(p))
assert str(root/"mathlib/.lake/build/lib/lean") in libraries
print(os.pathsep.join(libraries))
PY
)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:$deps"
compile() {
    local source="$1" module="$2"
    cp "$source" "$tmp/$module.lean"
    (cd "$tmp"; "$lean_bin" -j1 -s65536 -o "$module.olean" "$module.lean")
}
compile "$provider/lean/XuTriple.lean" XuTriple
while IFS= read -r module; do compile "$provider/lean-scalar-triplet-drift/$module.lean" "$module"; done <"$provider/lean-scalar-triplet-drift/replay-order.txt"
while IFS= read -r module; do compile "$source_dir/$module.lean" "$module"; done <MODULES.txt
cp VerifyXuStrictExponent.lean "$tmp/"
(cd "$tmp"; "$lean_bin" -j1 -s65536 VerifyXuStrictExponent.lean)
