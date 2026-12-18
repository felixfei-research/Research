# Explicit torus theta compression and distinct-particle Fourier form

Additive companion to the [published finite Fourier proof](https://github.com/felixfei-research/Research/tree/d5d9c29ac504bf3abedd478279db0d8a9ce4d58a/physics/mathematical-physics/spinful-filling-one-coulomb-charge-gap/lean-finite-fourier-charge-gap). No baseline source or lock is changed.

The audit checks the exact ordered distinct-particle Fourier energy identity,
orthonormality of the explicit magnetic theta family, and compression of
each integer Fourier multiplication mode to that span, including the Gaussian
factor and the finite Weyl phase. This does not identify the span with the
entire ground eigenspace of a closed magnetic Laplacian or prove a continuum
Coulomb form-domain/projection theorem.

Use the same pinned Lean 4.24.0 and dependency lock as that public baseline.
Supply persistent prepared outputs for the nine locked dependency checkouts
and the finite Fourier baseline, including `LLLOriginalFourierForm.olean`
and its import closure. The baseline verifier deletes its scratch outputs.
To prepare persistent outputs, follow that verifier's compiler and lock checks
and its extraction and hash checks from `PUBLIC-DEPENDENCIES.tsv`. Compile
`GinibreWall` and `IntegerOccupation` from those extracted sources in a scratch
folder you retain, then compile the baseline sources from the baseline source
directory in `BUILD-ORDER.txt` order into that same folder, following the
verifier's Lean flags. Set `LEAN_PATH` to that absolute output folder followed
by the nine prepared dependency library paths, in the same layout as the
baseline verifier. With this prepared path, run from the supplement directory:

```sh
shasum -a 256 -c SHA256SUMS
export LEAN_PATH=".:$LEAN_PATH"
for module in LLLDistinctPair LLLVacuumFormFactor LLLTorusTheta LLLThetaCompressionY LLLThetaUnfold; do
  lean -j1 -s65536 -o "$module.olean" "$module.lean" || exit
done
lean -j1 -s65536 VerifyTheta.lean
```

Author evidence is cumulative native compilation of the five modules and
a separate final type/axiom audit. This prepared-output recipe was checked statically, not replayed independently from scratch.
