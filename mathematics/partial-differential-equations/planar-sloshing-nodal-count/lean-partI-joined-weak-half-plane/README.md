# Both sloshing contacts and simplicity from the weak half-plane equation

This Lean supplement follows Part I, Sections 2–4 of Felix Dongting Fei's [Simplicity and exact free-surface nodal counts for planar sloshing](https://github.com/felixfei-research/Research/blob/c052a23a09e46134a1377b833b9eb20a229178fd/mathematics/partial-differential-equations/planar-sloshing-nodal-count/proof.md). For every nonzero mode in the shared real positive eigenspace, both physical free-surface contact values are nonzero. The real eigenspace has dimension one.

The proof starts with the weak half-plane equation (5). The Neumann trace construction and the contact argument use the same half-plane function, weighted flux, trace, tangential derivative and Hilbert transform, for the original and reflected charts. The code proves that the logarithmic potential differs from the half-plane mode by a constant, obtains the Hilbert trace identity (8), and uses it to rule out a zero at either contact. Neither the Hilbert trace identity nor the absence of an affine correction is an input.

The named inputs include the conformal chart and reflected endpoint identifications, the weak half-plane problem and corner estimates, the trace and moment hypotheses, the classical tested Poisson, Green, Hilbert and Plancherel results, homogeneous Neumann reflection and harmonic regularity, and the usual physical energy and trace principles. The code does not construct the physical Sobolev eigenproblem or its charts. It does not cover the complexification or the Part II nodal-count theorem.

## Replay

The previously released [contact modules at the pinned revision](https://github.com/felixfei-research/Research/tree/e2fab47b476955d6ce916c66fb5d98c4120d476b/mathematics/partial-differential-equations/planar-sloshing-nodal-count/lean-contact-nonvanishing-simplicity) are referenced, not repeated. This supplement includes the four weak Neumann trace modules needed by the joined theorem. The source list and exact Git blob IDs are in `PROVIDERS.tsv`.

Use Lean 4.24.0 and the prepared package checkout revisions in `lake-manifest.json`:

```sh
LEAN_BIN=/path/to/lean bash verify.sh /path/to/.lake/packages /path/to/contact-provider
```

The verifier checks the compiler, dependency revisions and source hashes, recompiles the providers from source in fresh scratch space, and checks the named theorem statements and their kernel dependencies. It does not download dependencies or reuse provider object files.
