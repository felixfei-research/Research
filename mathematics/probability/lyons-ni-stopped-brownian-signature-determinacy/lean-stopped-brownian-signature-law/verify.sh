#!/usr/bin/env bash
set -euo pipefail
[ "$#" = 2 ] || { echo 'usage: verify.sh OFFICIAL_RESEARCH_CHECKOUT PREPARED_PACKAGES_DIR' >&2; exit 2; }
here="$(cd -- "$(dirname -- "$0")" && pwd)"
public="$(cd -- "$1" && pwd)/mathematics/probability/lyons-ni-stopped-brownian-signature-determinacy"
packages="$(cd -- "$2" && pwd)"
lean="$(command -v "${LEAN:-lean}")"
[ "$("$lean" --githash)" = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b" ]
(cd -- "$here" && shasum -a 256 -c SHA256SUMS)
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
libpath=""
while read -r name pin; do
    checkout="$packages/$name"
    [ "$(git -C "$checkout" rev-parse HEAD)" = "$pin" ]
    [ -z "$(git -C "$checkout" status --porcelain --untracked-files=no)" ]
    lib="$checkout/.lake/build/lib/lean"
    if [ -d "$lib" ]; then
        libpath="$libpath:$lib"
    else
        [ "$name" = Cli ]
    fi
done < "$here/DEPS-PINS.txt"
export LEAN_PATH="$scratch$libpath"
while IFS=$'\t' read -r name sha src; do
    [ "$(git hash-object "$public/$src")" = "$sha" ]
    cp -- "$public/$src" "$scratch/$name"
done < "$here/PROVIDERS.tsv"
while IFS= read -r name; do cp -- "$here/$name" "$scratch/$name"; done < "$here/MODULES.txt"
cd -- "$scratch"
build_one() {
    "$lean" -j1 -o "${1%.lean}.olean" "$1" > "$1.log" 2>&1 || { cat "$1.log"; exit 1; }
    [ -f "${1%.lean}.olean" ]
}
while IFS=$'\t' read -r name _; do build_one "$name"; done < "$here/PROVIDERS.tsv"
while IFS= read -r name; do build_one "$name"; done < "$here/MODULES.txt"
python3 - <<'PY'
import pathlib, re
data = pathlib.Path("LyonsStoppedBrownianMain.lean.log").read_text()
rows = re.findall(r"'LyonsTransport\.actual_stopped_brownian_signature_determined' depends on axioms:\s*\[([^\]]*)\]", data)
if len(rows) != 1 or set(re.split(r",\s*", rows[0])) != {"propext","Classical.choice","Quot.sound"}:
    raise SystemExit("Invalid terminal axiom audit")
print("PASS LyonsTransport.actual_stopped_brownian_signature_determined: standard axioms only")
PY
