# Strict low-temperature gain for the tangent spin rotation

This supplement concerns the strict-gain direction in
[the manuscript](../proof.md#strict-gain-by-a-tangent-spin-rotation).
The terminal theorem is
`OverhauserActual.superthreshold_strict_gain_from_physical_dispersion`.
It gives one positive coupling cutoff such that for all smaller (g>0)
and `0 < τ ≤ exp(−Λ/√g)`, with
`Λ > π^(3/2)`, the unrestricted thermodynamic value is strictly
below the homogeneous value, under the physical readouts below.

The proof constructs a bounded interior trial from the exact sine
eigenfunction of the (min(x,y)) kernel. It derives the transverse
Coulomb logarithmic lower bound from actual disk overlap, derives the
thermal occupation contrast from the opposite Fock dispersion gaps, and
compares the actual four-sign exchange and diagonal cost integrals.
The two-orbital rotation identities and dominated convergence in the
exact rotated integrals give the small-angle energy expansion. The
coefficient and the nonzero test with strict gain are not inputs.

The supplied physical inputs are the homogeneous Fock gaps and slopes
on the supported tangent strip, the exact polar-convolution change of
variables, the integrability of the normalized Coulomb and Fock
readouts, and the thermodynamic admissibility and exact energy
representation of the rotation (including a bounded same-spin
diagonal fourth-order remainder). In particular the periodic
thermodynamic implementation and the homogeneous minimizer estimates
are not constructed here. This supplement does not prove the
high-temperature no-gain direction or the complete sharp-threshold
theorem.

Run `LEAN_BIN=/path/to/lean ./verify.sh /path/to/.lake/packages` with
official Lean 4.24.0 and the pinned prepared Mathlib cache. The script
verifies source hashes, builds in fresh scratch, and checks the named
axiom audits.
