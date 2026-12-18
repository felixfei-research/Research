# Lyons–Ni: transport of expected matrix developments

This supplement formalizes the arbitrary-competitor transform step in [the paper](https://github.com/felixfei-research/Research/blob/fa2558c1b1943c5365b87dbb6ebf9e21503ca907/mathematics/probability/lyons-ni-stopped-brownian-signature-determinacy/proof.tex#L46-L52). The reference law's exact matrix-development entries are assumed to be analytic as L²-valued functions on a connected open complex domain containing zero. The theorem proves equality of the actual expected finite matrix developments throughout that domain, hence at 1 when 1 belongs to it. It applies in particular to the skew-adjoint matrix tuples used in the paper.

Both laws have individually integrable word coordinates and almost surely belong to the same entire group-like tensor space used in the paper. `entireProjective` uses the paper's positive integer radii and the Euclidean projective tensor norm, expressed in the finite word basis as the infimum of costs of rank-one expansions. `entireProjective_iff` verifies equivalence with the weighted absolute word-sum encoding. This is a condition on each signature in the common state space, not an analytic moment assumption about the competing law. The proof derives square-integrability of each word from the shuffle identity, constructs the closed polynomial isometries, proves that the actual finite matrix developments are samplewise entire, identifies the source L² Taylor coefficients, and compares the transported analytic values with the actual competitor development. The competitor need not have an L²-analytic strip, an exponential moment, or positive radius for its **expected** tensor series.

The endpoint is `LyonsTransport.published_arbitrary_competitor_transform`. This supplement does not construct the stopped Brownian Stratonovich driver, prove the reference L² strip estimate for it, or prove the final unitary-transform separation theorem. It is not a full formalization of stopped Brownian signature determinacy.

Use Lean 4.24.0 (commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and a prepared official dependency cache pinned by `lake-manifest.json` (Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`). The replay reuses the [existing finite shuffle source](https://github.com/felixfei-research/Research/blob/78a6631dec48c864faa7e8891e29f840562a1515/mathematics/probability/lyons-ni-stopped-brownian-signature-determinacy/lean/SignatureShuffle.lean) from `../lean/SignatureShuffle.lean`. The command checks its exact Git blob before copying it into disposable scratch with this supplement’s sources. With the compiler on PATH and `LEAN_PACKAGES` set to the absolute prepared package directory, invoke the following from the supplement directory. Nothing is built into the checkout or the prepared dependency cache. The complete author replay ran with the same sources and order; this scratch-copy packaging gives the reproduction procedure.

```bash
set -euo pipefail
test "$(lean --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
test "$(git hash-object ../lean/SignatureShuffle.lean)" = 8d6fb14795324dfa414b5010e81a3dfa4c37fe6f
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
mkdir -- "$work/src" "$work/out"
cp -- ./*.lean SHA256SUMS lake-manifest.json lean-toolchain replay-order.txt "$work/src/"
cp -- ../lean/SignatureShuffle.lean "$work/src/"
cd -- "$work/src"
shasum -a 256 -c SHA256SUMS
python3 - "$LEAN_PACKAGES" <<'PY'
import json, pathlib, subprocess, sys
root = pathlib.Path(sys.argv[1]).resolve(strict=True)
for p in json.load(open("lake-manifest.json", encoding="utf-8"))["packages"]:
    dep = root / p["name"]
    git = lambda *cmd: subprocess.check_output(["git", "-C", str(dep), *cmd], text=True).strip()
    if git("rev-parse", "HEAD") != p["rev"] or git("status", "--porcelain", "--untracked-files=no"):
        raise SystemExit(f"Unexpected checkout: {p['name']}")
    if p["name"] == "mathlib" and not (dep / ".lake/build/lib/lean").is_dir():
        raise SystemExit(f"Missing compiled dependency: {p['name']}")
PY
out="$work/out"
export LEAN_PATH="$out"
for d in "$LEAN_PACKAGES"/*; do
  [ -d "$d/.lake/build/lib/lean" ] && LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"
done
while IFS= read -r src; do
  lean -j1 -s65536 -o "$out/${src%.lean}.olean" "$src"
done < replay-order.txt
shasum -a 256 -c SHA256SUMS
```
