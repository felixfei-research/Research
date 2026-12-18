#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "$0")" && pwd)
: "${LYONS_PUBLIC_CHECKOUT:?set to a Git checkout containing the immutable public dependency revision}"
: "${LYONS_PACKAGES_DIR:?set to the prepared compiled Git package directory}"
PUBLIC_PIN=76b8736f1d5ea007e445a5637d63eb982ca035a9
COMPILER=797c613eb9b6d4ec95db23e3e00af9ac6657f24b
PROJECT=mathematics/probability/lyons-ni-stopped-brownian-signature-determinacy
LEAN=${LYONS_LEAN:-lean}
test "$("$LEAN" --short-version)" = 4.24.0
test "$("$LEAN" --githash)" = "$COMPILER"
(cd "$ROOT"; shasum -a 256 -c SHA256SUMS)
S=$(mktemp -d)
trap 'rm -rf -- "$S"' EXIT
: > "$S/deps.list"
while IFS=$'\t' read -r hash relative; do
  name=${relative##*/}
  ref="$PUBLIC_PIN:$PROJECT/$relative"
  test "$(git -C "$LYONS_PUBLIC_CHECKOUT" rev-parse "$ref")" = "$hash"
  git -C "$LYONS_PUBLIC_CHECKOUT" show "$ref" > "$S/$name"
  test "$(git hash-object "$S/$name")" = "$hash"
  case "$name" in *.lean) printf '%s\n' "${name%.lean}" >> "$S/deps.list";; esac
done < "$ROOT/PUBLIC-DEPENDENCIES.tsv"
python3 - "$S/lake-manifest.json" > "$S/packages.tsv" <<'PY'
import json,sys
with open(sys.argv[1]) as fh:
    packages=json.load(fh)["packages"]
if len(packages)!=9:
    raise SystemExit("expected precisely nine pinned packages")
for p in packages:
    print(p["name"],p["rev"],sep="\t")
PY
LIB="$S"
while IFS=$'\t' read -r name rev; do
  p="$LYONS_PACKAGES_DIR/$name"
  test "$(git -C "$p" rev-parse HEAD)" = "$rev"
  test -z "$(git -C "$p" status --porcelain --untracked-files=no)"
  test -d "$p/.lake/build/lib/lean"
  LIB="$LIB:$p/.lake/build/lib/lean"
done < "$S/packages.tsv"
export LEAN_PATH="$LIB"
while IFS= read -r m; do
  (cd "$S"; "$LEAN" -j1 -s65536 -o "$m.olean" "$m.lean")
done < "$S/deps.list"
while IFS= read -r m; do
  cp "$ROOT/$m.lean" "$S/$m.lean"
  (cd "$S"; "$LEAN" -j1 -s65536 -o "$m.olean" "$m.lean")
done < "$ROOT/MODULES.txt"
cp "$ROOT/VerifyLyonsLawDetermination.lean" "$S/"
(cd "$S"; "$LEAN" -j1 -s65536 VerifyLyonsLawDetermination.lean) | tee "$S/audit.log"
python3 - "$S/audit.log" <<'PY'
import re,sys
text=open(sys.argv[1]).read()
names=["projective_word_borel","projective_tendsto_iff","projective_and_word_metrics_cofinal","actual_matrixDev_unitary","signature_law_determined_by_developments","published_reference_analytic_law_determination"]
for n in names:
    pattern=rf"'LyonsTransport\.{n}' depends on axioms:\s*\[([^\]]+)\]"
    hits=re.findall(pattern,text)
    if len(hits)!=1 or {x.strip() for x in hits[0].split(",")} != {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("unexpected axiom report: "+n)
PY
