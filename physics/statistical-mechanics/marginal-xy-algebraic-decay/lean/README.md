# Lean certificate: separated-shell cost in the marginal XY model

Companion to “Summing the cost of rotation” in Felix Dongting Fei, *Algebraic decay of correlations in the two-dimensional XY model with inverse-fourth interactions* (17 December 2026).

For gap d, the band indexed by j and offsets r = 0,…,d counts a squared profile entry at most d+1 times. The kernel uses (1/4)^d, exactly 2^(-2d), and exp(ε(d+1)). For ε ≤ log(3/2), the total over every finite starting-shell and gap truncation is at most (384/7) times the squared profile sum, independently of both truncations. The proof bounds the finite geometric series directly. This certificate covers the discrete separated-shell sum, not the contour argument, physical shell counting, or correlation bootstrap.

With Elan, run from this directory:

```sh
lake exe cache get
lake build XYShell
lake env lean Verify.lean
```
