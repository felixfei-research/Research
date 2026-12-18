# Gevrey and optimized truncation bounds for the bound branch

This supplement formalizes the quantitative coefficient and remainder clauses in the manuscript's “Quasimodes and endpoint derivatives” section, given the stated threshold and weighted Coulomb inputs. It uses the exact physical shift `A = H(g_c)+1/2` and `W = −V`, so the scalar remainder is for `E(g_c−ε)+1/2`. The operators act from their common linear domain into the real symmetry Hilbert space.

The analytic inputs are the manuscript's weighted reduced inverse estimate (2), weighted profile monotonicity and embedding, its relative-coordinate Hardy/source norm bounds, the exact projected recursion and energy pairing, and the normalized physical bound eigenpair on the real bound side. The local overlap assumption follows from the stated convergence of the normalized states by shrinking the positive parameter interval. These inputs are not formalized here. The proof derives the squared-factorial coefficient and finite-truncation bounds, uniformly for positive `ε` with `n² ε` small, and gives an explicit admissible floor choice of order `ε⁻¹ᐟ²` yielding `O(exp(−c/√ε))`. It does not prove the Coulomb realization, spectral gap, endpoint differentiability or resonance continuation.

The verifier uses [the existing finite polynomial module](../lean/) and its locked package revisions. The expected provider is this [frozen official version](https://github.com/felixfei-research/Research/tree/d80cae5f9eb410db324cdf7788afa8a69a222115/physics/mathematical-physics/two-electron-critical-charge-bound-branch/lean). With its compiled Mathlib packages and Lean 4.24.0:

```sh
bash verify.sh /path/to/.lake/packages
```

An optional second argument gives the unchanged provider directory. The verifier prints theorem statements and their axiom dependencies.
