# Spherical Fisher–Hartwig: absolute cap normalization in equation (6)

This Lean supplement proves equation (6) of the [paper](../proof.md) for the explicit normalized Beta-moment product on the right of equation (4), including its exponential centering. For every real cap exponent a ≥ 0, including integers, division by N^(a²/2) converges to the stated positive coefficient with m = floor(a). The one-charge constant is characterized by a convergent log series and the actual uncapped Gamma quotient limit. The supplement does not prove the separate spherical-ensemble expectation identity, joint-density or Gram representation, or either full theorem.

The author compiled the exact modules cumulatively on pinned official Lean 4.24.0 and audited the exact final declarations with only standard axioms. The following is a clean prepared replay recipe, not a report of a clean full rerun.

## Replay

Use Bash, `sha256sum`, official Lean at compiler Git hash `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, and prepared read-only build artifacts from all nine clean dependency revisions in `lake-manifest.json`. After verifying the pinned dependency checkouts, put their compiled artifact directories in the colon-separated `DEPENDENCY_LEAN_PATH`. Run from this directory.

```sh
set -eu
: "${DEPENDENCY_LEAN_PATH:?set the verified dependency artifact paths}"
test "$(lean --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
mkdir "$scratch/out"
cp -- ./*.lean FH-EQ6-ORDER.txt FH-EQ6-SOURCES.sha256 "$scratch/"
cd "$scratch"
sha256sum -c FH-EQ6-SOURCES.sha256
export LEAN_PATH="$scratch/out:$DEPENDENCY_LEAN_PATH"
while IFS= read -r module; do
  lean -j1 -s65536 -o "$scratch/out/$module.olean" "$module.lean"
done < FH-EQ6-ORDER.txt
```

The last module checks the two limit statements and the explicit coefficient. Require only `propext`, `Classical.choice`, and `Quot.sound` in the audit.
