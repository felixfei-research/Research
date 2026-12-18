# Uniform local frequency bias of the positive block model

This Lean companion verifies equation (P.14) of Section 7.4 of *Mori–Zwanzig Observed History*. It uses the rational block formula (P.13) with exact lag values. Under the half-line Lipschitz and exponential decay bounds (P.1), the comparison with the original Laplace transform at the shifted argument `z + 1/T` has error at most `A (T⁻² + √h)`, uniformly over compact subsets of `Re z > −γ/4`, `T = Nh ≥ 1`, and sufficiently small positive `h`.

The proof works in a complex Banach space, including a finite-dimensional operator space with its operator norm. It verifies the guarded finite left-cell comparison and the `T⁻²` taper-to-shift estimate without differentiating the original correlation. It does not verify the zero multiplicities, inverse-resolvent pole cluster, or residue convergence in (P.15).

- `MZBlockBias.compact_exact_block_frequency_bias`: the uniform compact-set bound.
- `MZBlockBias.exact_block_frequency_bias`: the explicit bounded-frequency estimate.
- `VerifyPositiveBlockBias.lean`: named theorem axiom audit.

With Lean 4.24.0 and the locked Mathlib dependencies, run `bash verify.sh`. The script uses an ordinary Lake build, or an existing compatible read-only Mathlib cache in serial mode when `MATHLIB_LEAN_PATH` is set to a colon-separated search path containing the pinned Mathlib and dependency build directories. Serial mode writes only to a temporary directory.
