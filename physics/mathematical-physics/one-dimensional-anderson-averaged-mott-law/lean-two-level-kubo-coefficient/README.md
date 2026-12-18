# Two-level and Kubo coefficient extraction

This supplement accompanies the two-level coefficient calculation at the end of [The averaged Mott–Berezinskii law for the one-dimensional Anderson model](https://github.com/felixfei-research/Research/blob/cfd3c00e696d2e2d08ebbc9d2e7c182940be48e2/physics/mathematical-physics/one-dimensional-anderson-averaged-mott-law/proof.md). It provides a conditional proof of the coefficient in Theorem 2 from its cut-strip convergence and near-diagonal tail inputs, not a formalization of the stochastic Anderson limit.

The proof constructs normalized orthogonal eigenvectors of the real two-site matrix, derives the mixing cancellation with the lifted column weights and current factor, and changes variables along both signed tuning branches at fixed mean. It integrates the square-root singularity in the connector variable exactly to obtain the velocity-density factor (x−y)²/2. For the physical Kubo window x>0>y with δ<x−y≤1, it integrates the density with the factor π/(x−y). It also verifies the pushforward and normalization from the unscaled velocity measure to the scaled conductivity integral. Removing the strip cutoff using the stated tail estimate yields πn₀²/(6γ₀³). The endpoint takes `ENNReal.toReal` of the normalized weighted integrals. Read it in the physical setting where these integrals are finite; neither finiteness nor construction of the velocity correlation measure `Φ` is proved here.

The endpoint density and Lyapunov distance prefactors, the cut-strip limit for the rescaled velocity law, and its near-diagonal bound are inputs. The supplement does not establish localization, the two-site stochastic conditional estimate, the transfer-matrix local limit theorem, the existence of the limiting density of states, or the stochastic parts of either main theorem.

## Verify

Use Lean 4.24.0 and built Mathlib dependencies at the revisions in `lake-manifest.json`.

```sh
bash verify.sh /path/to/.lake/packages
```

The verifier checks source hashes, builds in a fresh directory, and prints the statements and axiom audits.
