# Algebraic decay for the marginal two-dimensional XY model

This Lean supplement proves the [paper's correlation bound](../proof.md) for the actual normalized finite-volume angular Gibbs law. For each nonnegative inverse-fourth envelope constant B, the same positive exponent and finite prefactor work for all finite embeddings in the square lattice and square tori with their respective distances, all nonnegative couplings satisfying the envelope, and all spin pairs. The cosine correlation is nonnegative. The bound also passes to already convergent correlations at convergent distances; the supplement does not prove existence of thermodynamic limits or identify a sharp exponent.

The exact source was checked by cumulative native compilation on official Lean 4.24.0, compiler Git hash `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, against Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The final exact audit of the normalized correlation, finite claim and limit inheritance passed with only standard axioms. The following clean full recipe was not itself run as a single clean replay.

## Prepared replay

Use Bash, `sha256sum`, and trusted compiled artifacts matching all nine clean source revisions in `lake-manifest.json`. Verify the clean pinned package revisions, and set `DEPENDENCY_LEAN_PATH` to the colon-separated prepared Lean artifact directories. From this directory run:

```sh
set -eu
: "${DEPENDENCY_LEAN_PATH:?set the verified prepared dependency artifact path}"
test "$(lean --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
test "$(git hash-object ../lean/XYShell.lean)" = 6c5fb3ce5721ce29aa9dac16e3b26d4b96f373ac
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
mkdir "$scratch/out"
cp -- ./*.lean FINAL-COMPILE-ORDER.txt FINAL-XY-SOURCES.sha256 "$scratch/"
cp -- ../lean/XYShell.lean "$scratch/"
cd "$scratch"
sha256sum -c FINAL-XY-SOURCES.sha256
export LEAN_PATH="$scratch/out:$DEPENDENCY_LEAN_PATH"
while IFS= read -r module; do
  lean -j1 -s65536 -o "$scratch/out/$module.olean" "$module.lean"
done < FINAL-COMPILE-ORDER.txt
```

Require only `propext`, `Classical.choice`, and `Quot.sound` for the three named declarations in the final audit. The exact earlier shell module is reused from its existing sibling, not republished or modified.
