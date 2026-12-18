# Ginibre wall free energy: equation (1)

This supplement formalizes [equation (1)](../proof.md) for the normalized complex Ginibre probability that all eigenvalues lie to the right of a fixed wall at real \(a\geq\sqrt2\), including equality. It proves the printed \(N^2\), \(N\log N\), and \(N\) terms with the stated integral coefficient and an actual \(o(N)\) remainder. It does not cover the microscopic kernel, marked Airy limit, or strip tightness.

The exact final theorem and its two companion declarations were audited on the pinned Lean 4.24.0 compiler (Git hash `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) with Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Author verification was cumulative native elaboration, followed by the exact final audit, which reported only the standard axioms. The clean full sequence below is a reproduction recipe, not a rerun claim.

## Prepared replay

Use trusted compiled artifacts from the nine clean package revisions in `../lean-exact-wall-probability/lake-manifest.json` (Git blob `edcf97e1242693de4239c09b6fc34d0558863970`). The artifact directories must cover all imports in this package, not only those of the earlier finite-wall proof. Check the compiler with `lean --githash` and the package sources against that manifest. Set `DEPENDENCY_LEAN_PATH` to the colon-separated prepared artifact directories for the locked packages. Run from this package directory; the existing source files are copied to disposable output, not changed or built in place.

```sh
set -eu
: "${DEPENDENCY_LEAN_PATH:?set the verified prepared dependency artifact path}"
test "$(lean --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
test "$(git hash-object ../lean-exact-wall-probability/lake-manifest.json)" = edcf97e1242693de4239c09b6fc34d0558863970
test "$(git hash-object ../lean-exact-wall-probability/GinibreWall.lean)" = 6c7f7e20e64fb2d11261791c8a78f1263cb34555
test "$(git hash-object ../lean/NilpotentTrace.lean)" = f9705ced936aebbf54ec2049e0a951df183602c5
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp -- ./*.lean FINAL-COMPILE-ORDER.txt FINAL-GINIBRE-SOURCES.sha256 "$out/"
cp -- ../lean-exact-wall-probability/GinibreWall.lean ../lean/NilpotentTrace.lean "$out/"
cp -- ../lean-exact-wall-probability/lean-toolchain ../lean-exact-wall-probability/lake-manifest.json "$out/"
cd "$out"
sha256sum -c FINAL-GINIBRE-SOURCES.sha256
export LEAN_PATH="$out:$DEPENDENCY_LEAN_PATH"
while IFS= read -r module; do
  lean -j1 -s65536 -o "$out/$module.olean" "$module.lean"
done < FINAL-COMPILE-ORDER.txt
```

The last module prints the exact declarations and their axiom reports. Require only `propext`, `Classical.choice`, and `Quot.sound`.
