# Complementary Lamperti spectral dilation

This Lean supplement checks the uniform spectral dilation in §2 of the [paper](../integrated-fbm-strict-persistence.pdf) on **integrated** fractional Brownian motion. The process is the time integral of fractional Brownian motion; this is not a result about persistence of ordinary fractional Brownian motion.

For a fixed complementary pair of normalized Lamperti Euler products it derives strict comparison away from zero and quadratic-coefficient ordering, then gives one dilation valid at all frequencies. Continuity, the local fourth-order remainders and the power-law tail bounds are inputs. The identification with the physical spectra, the Gaussian persistence comparison, and the full exponent theorem are outside the supplement.

## Replay

Run from this directory with Elan and the checked-in Lake lock:

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake env lean -j 1 ComplementaryLampertiDilation.lean
```

Lean v4.24.0; Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The explicit audit is
`IntegratedFBM.complementary_lamperti_products_have_uniform_strict_dilation`.
