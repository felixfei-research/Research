# Finite-chain breather tail profiles

This Lean supplement verifies the distance-dependent profile bound and the normalized
C² limit in Part III, §2, equation (5) of [the manuscript](../proof.md). It uses the
actual finite path with its missing endpoint neighbors, the nonlinear pinning
`|q|^(2k−2) q`, and the Neumann–Dirichlet equations on the quarter-period
interval. The same result holds simultaneously to either side of the chosen
center, including the unequal side lengths of an even-site chain.

Given an existing classical branch approaching the isolated central oscillator,
the proof establishes the bound of order ε^distance by a finite weighted maximum
and derives convergence of the rescaled profile and its first two phase
derivatives in uniform norm. The limiting coefficients obey precisely
ν_*² w_j'' = w_(j−1), with zero initial derivative and zero value at the far
quarter-period endpoint; the proof derives their alternating strict interior sign
and a nonzero derivative at that endpoint. The integral inverse and its
bounds are verified directly.

The implicit-function construction of the branch is an input, not a Lean
conclusion. The supplementary estimate on the derivative with respect to
ε, and the later Floquet, essential-spectrum and semigroup-gap arguments,
are not formalized by this supplement.

Run `./verify.sh /path/to/.lake/packages` with the pinned Lean toolchain and
prepared Mathlib packages. The runner uses fresh scratch and prints the
theorem statements and axiom audits.
