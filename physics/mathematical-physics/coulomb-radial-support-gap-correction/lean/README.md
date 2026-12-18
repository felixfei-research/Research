# Lean certificate: the two wrong-label radial slack bounds

Companion to “Exact radial model, one-sided scales” in Felix Dongting Fei’s two-electron radial support-gap correction manuscript (17 December 2026).

Given the stated radial slack derivative, continuity and nonnegative boundary slack, the certificate proves the uniform estimate U ≥ (J−η)v on both sides of a gap partner for each positive η and all sufficiently small inward distances v. The right side has T→a and wrong label x≥b; the left side has T→b and wrong label x≤a bounded below in the physical radial support. The proof uses monotonicity of the actual reciprocal-square kernel, one-sided limits, and an interior mean-value bound extended to the boundary by continuity. It does not construct the transport map or derive the variational, quantile or quantum conclusions.

With Elan, run from this directory:

```sh
lake exe cache get
lake build CoulombGap
lake env lean Verify.lean
```
