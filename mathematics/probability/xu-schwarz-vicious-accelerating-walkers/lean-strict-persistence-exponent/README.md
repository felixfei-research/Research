# Strict Xu–Schwarz exponent bound

This supplement checks the strict comparison in the manuscript's “Product subharmonicity and the strict exponent comparison” section: for every (Nge3), the principal persistence exponent is strictly below (N(N-1)/8), under the stated scalar and killed-semigroup inputs.

The finite product is indexed by ordered increasing pairs, with variance-two scalar factors. The proof computes its generator by first and second derivatives, reindexes the signed incidence cross terms by ascending triples, and uses the already formalized positive reciprocal-slope comparison. It checks the explicit Brownian-to-Lamperti path transform, the sign of the relative velocity at a first collision, and the stopped product's killed limit by dominated convergence. Positivity of the time-integrated drift on the first localized interval gives a strict inequality for the actual killed terminal expectation. Integrating against the positive principal left eigenmeasure yields the strict exponent bound.

Inputs are the stated scalar harmonic equation, positivity, regularity, homogeneity and boundary/growth facts for the normalized variance-two profile; the standard stopped Itô identity for the actual Lamperti path with the physical differential generator, its localization facts and path-supremum moments; and the manuscript's previous principal left-eigenmeasure identification. The proof does not construct the Brownian law, prove stochastic integration or the principal spectral theorem, or establish a numerical exponent, wedge comparison or sharp asymptotic.

The verifier checks the exact incumbent source blobs listed in `PROVIDERS.tsv` and uses their locked Mathlib dependency versions. Its source baseline is the [existing manuscript tree](https://github.com/felixfei-research/Research/tree/cdf48f98ef918ca572bc51d901464526b2aa1898/mathematics/probability/xu-schwarz-vicious-accelerating-walkers). Use Lean 4.24.0 and already compiled lock dependencies:

```sh
bash verify.sh /path/to/.lake/packages
```

An optional second argument gives the path to the unchanged manuscript directory. The audit prints theorem statements and axiom dependencies.
