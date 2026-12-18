# Near-critical Poisson cavity law and hyperbolic spectral transfer

This Lean supplement verifies the actual high-energy hyperbolic gap, unbounded-offspring contraction and transfer to the absolutely continuous projection **under explicit boundary-law and remaining analytic inputs** in [Absence of Quenched Absolutely Continuous Spectrum on Near-Critical Poisson Galton–Watson Trees](https://github.com/felixfei-research/Research/blob/98f04ea43e5f3e6218665f886ed592e9b3da4dd5/mathematics/probability/near-critical-poisson-gw-no-ac-spectrum/proof.md) (Felix Dongting Fei, 17 December 2026; proof blob `79113f66e3d829a782cb77f1580a3a0998fc0655`).

`GWNoAC.actual_high_energy_gap` proves the stated high-energy two-isometry deficit with the exact constant `4 − 2√3`, on real L² of the upper half-plane with the measure `(Im z)⁻² d²z`. The proof verifies this measure's invariance under translations, inversion, and positive dilations by the real Jacobian, and checks the exact parabolic normalization and pullback conjugacy for the two original energy-dependent Möbius maps. Instead of the manuscript's free-group/direct-integral argument, it uses a direct four-chamber weighted Young estimate with the same constant. No high-energy gap, group decomposition, or representation norm estimate is assumed.

`GWNoAC.no_ac_with_actual_high_energy` derives a common right-neighborhood of one, reality of the conditioned boundary law, and almost-sure vanishing of the supplied absolutely continuous projection, also after restriction to a survival event. It checks the normalized conditioned Poisson series, the real/upper-half-plane dichotomy for the actual complex product-and-sum recursion, a factorial bound for the unbounded multi-child sum, the two-/four-step strict contraction, the smoothed fixed-point contradiction, the full parent-side Schur induction and countable Fubini transfer. Cyclicity of the root is not assumed.

The model inputs are the Poisson branching/marking and boundary Schur laws, conull finite boundary values, and the vertex-vector spectral density and projection identities. The file does not construct the random-tree adjacency or prove those inputs from it. The remaining analytic inputs are the bounded-energy two-isometry gap ([Becker–Oltman, Lemma 2.1](https://arxiv.org/abs/2609.38017)), nonzero measurable equivariant smoothing on the actual space, and the polynomial convolution estimate (Becker–Oltman, Proposition 2.2). These inputs are explicit in `ConcreteBoundaryInputs`. The integrated result is not an unconditional formalization of the published adjacency theorem.

## Prepared replay

Use Lean 4.24.0 and prepared builds matching the exact `lake-manifest.json` revisions. The only separate source dependency is the public [GWHighEnergy.lean](https://github.com/felixfei-research/Research/blob/98f04ea43e5f3e6218665f886ed592e9b3da4dd5/mathematics/probability/near-critical-poisson-gw-no-ac-spectrum/lean/GWHighEnergy.lean), blob `3428ddf1b5677a781d39740dcf53c4104f027513`. In a clone containing that commit, obtain the exact source:

```sh
git show 98f04ea43e5f3e6218665f886ed592e9b3da4dd5:mathematics/probability/near-critical-poisson-gw-no-ac-spectrum/lean/GWHighEnergy.lean > /path/to/GWHighEnergy.lean
```

Run `./verify.sh /path/to/prepared/.lake/packages /path/to/GWHighEnergy.lean`. The script compiles the pinned dependency and local sources in a fresh disposable directory, never writes to the prepared cache and checks the named standard axioms. It does not acquire the toolchain or prepare package builds.
