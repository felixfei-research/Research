# Three-level volume gap

This Lean supplement verifies the deterministic conclusions of Part IV, §6 of [the manuscript](../proof.md) for dimensions two and three: the smallest admissible three-level volume lies strictly between two and three times the one-well volume, and a minimizing phase frame has only one phase of positive volume.

The proof uses the exact anisotropic ellipsoid volume and derives the strict Bessel-root comparisons by summing the integer-order Bessel series with controlled tails in dimension two and by comparing sine and cosine in dimension three. It derives the single-phase conclusion by accounting for each low eigenvalue in the direct sum, including multiplicities.

The bounded quasi-open Dirichlet spectral operator is an interface. Inputs are the usual ordered spectrum, classical separated ball modes and root identification, translation and simplicity of the ellipsoid ground state, Sobolev Faber–Krahn and Krahn–Szegő bounds with their equality decomposition into the two translated wells, and existence of a bounded minimizer (the Mazzoleni–Pratelli input). The direct-sum input assigns three distinct low modes to local level indices in the equality case and for a given phase frame. Neither the three-level volume gap nor the feasible third-level ball bound at its specified radius is an input. The stochastic rate, Eq. (8), the construction of the conditioned eigenframes, and the IDS are not proved here.

Run `./verify.sh /path/to/.lake/packages` with the pinned Lean toolchain and prepared Mathlib packages. The runner builds in a fresh directory and checks the theorem statements and their axioms.
