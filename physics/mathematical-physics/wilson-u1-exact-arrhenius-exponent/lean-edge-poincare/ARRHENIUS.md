# Wilson U(1): the exact gauge-invariant Arrhenius exponent

`WilsonUpper.wilson_arrhenius` proves the [paper's principal theorem](../proof.md): for the original normalized square-torus compact edge-angle Gibbs measure, if L²/β tends to a positive finite constant as β grows, the optimal smooth gauge-invariant Poincaré constant has β⁻¹ log asymptotic equal to 2. The Lean index is n = L−1. The optimum is the infimum of nonnegative constants for all smooth real gauge-invariant tests, with the sum of squared unit-speed edge derivatives.

The proof uses the already verified [edge Poincaré upper bound](README.md). For the lower bound it constructs the genuine smooth winding-parity observable, bounds its ±1 masses under the original Gibbs law by moving a heavy finite bin of the sum modulo 4π, and controls its energy by the physical cut bands. The exact lattice symmetry treats every plaquette, including the one omitted in the quotient coordinates. The lower argument proves the logarithmic exponent, not the paper's displayed polynomial prefactor. There is no SDE, path-law, general-group, or continuum theorem here.

## Replay

Copy only these additive files into the existing `lean-edge-poincare/` directory. The runner checks the exact existing proof sources first released at [8c16f2ac](https://github.com/felixfei-research/Research/tree/8c16f2acaba43c575b8e02ce9b3acd4409913934/physics/mathematical-physics/wilson-u1-exact-arrhenius-exponent/lean-edge-poincare), the original torus-lift source, Lean 4.24.0 and all nine prepared locked dependency revisions. It runs direct serial Lean in disposable output; no downloads, shared-cache writes, or clean Lake build are claimed.

    LEAN_PACKAGES=/path/to/.lake/packages LEAN_BIN=/path/to/lean bash verify-arrhenius.sh

If reviewing the additions separately, set `WILSON_UPPER_DIR` to the existing exact upper directory. The torus lift defaults to the original `lean/WilsonTorusLift.lean` beside it; `WILSON_TORUS_LIFT` may point to a byte-identical copy.
