# Periodic Benjamin–Ono: finite weak shift words in Lean 4

This package checks the finite-word argument in Sections 2 and 3 of the [paper](../periodic-benjamin-ono-zero-dispersion-real-l2.pdf). It assumes the common weak limit for single propagators and the exact scalar rank-one Duhamel identity. It proves that the two regulator families then have the same finite weak shift-word limits, including the repeated words in positive Fourier modes and norm-varying inputs.

This is not a formalization of the full zero-dispersion PDE theorem. The package does not establish the physical resolvent limit or derive the Duhamel premise for the unbounded operators.

- [Lean source](BOFiniteWordWeakLimit.lean)
- [Verification and axiom audits](verification.json)

To replay, use Lean **4.24.0** and a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). In that checkout, run:

```sh
lake env lean /absolute/path/to/BOFiniteWordWeakLimit.lean
```

## Actual resolvent Schur inversion, interior Hardy kernel diagonal and spectral measure estimates (R1)

Six new author-native proof sources with 29 distinct named standard-axiom checks passed independent mathematical/source/evidence inspection (not an independent compiler replay). In the original Lemma 1, the actual common-domain Schur inverse gives Eq. (5) from the linear inverse equations; the second-resolvent identity controls the perturbation, and weak scalar pairings pass the rank-one term without a product of weak limits. The normalized geometric Hardy vector exists by absolute summability and its exact shift decomposition gives Eq. (6) and the uniform **interior** column-product bound. The literal complex Cauchy transform of a probability spectral measure with bounded second moment gives the strictly positive imaginary lower bound, nonzero limiting denominator and Eq. (3) high-imaginary error by actual integrals. The physical Hardy differential/Toeplitz realizations and compressed inverse/domain, spectral representation, weak normal-family extraction and Hardy boundary/logarithmic arguments remain outside this increment. It is not the whole Lemma 1 or PDE theorem. Original finite-word source and manuscript unchanged.

Replay `BUILD-ORDER-ACTUAL-REGULATOR-SCHUR-HARDY-SPECTRAL-R1.txt`; exact audit evidence `native-audit-actual-regulator-schur-hardy-spectral-R1.json` and `SHA256SUMS-R1`.

## Actual normalized Haar Hardy space and differential/Blaschke identities (R2)

Eight new author-native proof sources and 56 distinct named standard-axiom checks (55 theorems and one definition), independently inspected; not an independent compiler replay. The literal normalized Haar AddCircle L² Hardy subspace is the closed span of nonnegative exponential monomials, with a genuine orthonormal total basis and actual unilateral shift given by multiplication by the first Fourier character. The unbounded normalized Fourier generator has the true square-summable weighted-coefficient domain, a linear symmetric action, all polynomial basis vectors in its domain and dense domain. The physical manuscript period is 2π; other periods would rescale the generator. The rational Blaschke shift is constructed by a Banach-algebra inverse, is isometric and has exactly the geometric-kernel line as the range complement. Here b=conj(a). The actual boundary disk automorphism has norm one and the proved Poisson derivative; for differentiable circle functions the exact pointwise Leibniz compression and integral Toeplitz pairing in Eq. (4) follow. Actual L² bounded-core multiplier and orthogonal projection give core strong convergence, and the actual Fourier head-tail estimate has arbitrarily small derivative relative coefficient.

The rational operator has not yet been identified with the boundary multiplier on the entire unbounded Hardy H¹ domain; domain invariance, full unbounded compression/inverse, spectral representation, boundary Hardy/logarithmic arguments and full regulator-selection/PDE theorem remain separate. Original paper, R1 and finite-word source unchanged.

Replay `BUILD-ORDER-ACTUAL-PHYSICAL-HARDY-BLASCHKE-DERIVATIVE-R2.txt` after R1. Audit `native-audit-actual-physical-hardy-blaschke-derivative-R2.json` and `SHA256SUMS-R2`.

## Actual positive and zero regulator nonreal resolvents (R3)

Nine new proof sources with 56 distinct named checks (52 theorems and four definitions), author-native Lean checks and scoped independent mathematics/source/evidence review passed (not an independent compiler replay). For the actual period-2π Hardy L² space and weighted Fourier domain, the continuous representative from absolutely convergent Fourier series has that very same L² class. Actual L²-symbol Toeplitz multiplication and orthogonal projection on the domain are arbitrarily small relative to D. For every positive d, this gives both genuine inverse identities at every nonreal z, with the resolvent norm bound 1/|Im z|, by the explicit Fourier inverse, large imaginary-axis Neumann factor and finite continuation within each half-plane. For d=0 and bounded real symbols, the actual bounded Toeplitz on the full Hardy L² space likewise has every nonreal resolvent and agrees with the former action on the derivative domain. Adjoint reflection, the imaginary-diagonal identity, the high-imaginary Eq. (3) estimate and conditional nonvanishing of a scalar limit are proved directly from the inverse equations.

This does not export a spectral/self-adjointness theorem, a mixed-domain common-vector family limit, physical Blaschke operator Eq. (4)/(5), normal-family or Hardy boundary/logarithmic selection, or the full PDE theorem. D is the coefficient n multiplier; outside period 2π, rescale by 2π/T for -i∂x. Original manuscript and prior supplements unchanged.

Replay `BUILD-ORDER-ACTUAL-POSITIVE-ZERO-ALL-NONREAL-R3.txt` after R1 and R2. Audit `native-audit-actual-positive-zero-all-nonreal-R3.json` and `SHA256SUMS-R3`.
