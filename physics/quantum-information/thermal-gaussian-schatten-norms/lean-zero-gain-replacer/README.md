# Zero-gain thermal replacers have unbounded Schatten norm

This Lean project formalizes the finite-exponent unboundedness conclusion in Part I, §7 and Part II, §7 of [*Sharp Schatten norms and extremizers for products of phase-insensitive bosonic Gaussian channels*](https://github.com/felixfei-research/Research/blob/main/physics/quantum-information/thermal-gaussian-schatten-norms/proof.md). It includes a single thermal replacer, every nonempty finite product of replacers, and the thermal-product witness for a product with a zero-gain first mode. The product result uses the paper's exact thermal action (mean occupation n maps to h n + e), with every other input mode in vacuum. It proves normalization, the output spectrum, exact tensor factorization of the diagonal Schatten norms, and ratios exceeding any finite bound for real 1 < p < ∞ and 1 ≤ q < ∞.

The result is on the actual number-basis diagonal spectra of the thermal inputs and outputs. It supplies the zero-gain lower witness, not the positive-gain norm or extremizer theorem, a construction of the full noncommutative channel, or the p = 1 and infinite-exponent endpoints.

With the pinned Lean/Mathlib versions:

```sh
lake build
lake env lean Verify.lean
```
