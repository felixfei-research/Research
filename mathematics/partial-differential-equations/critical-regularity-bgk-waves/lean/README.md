# Finite scale mixing: a Lean certificate

This supplement verifies the finite geometric-envelope estimate used in Part I of *Critical-regularity BGK waves for the periodic Vlasov–Poisson equation*. For forward and backward envelope factors a and b in [0, 1), the diagonal is counted once, and the constant is 1/(1−a) + b/(1−b). The norm estimate assumes a common bound on the norms of the translated coefficient vectors. It does not assume disjointness of profiles.

The certificate does not derive the Littlewood–Paley bounds, establish a concrete ℓ^q shift norm or equal-coefficient gain, or verify the BGK wave theorem.

Run `bash verify.sh` with Lean 4.24.0. The script builds against the committed Mathlib lock and checks the three theorem audits.
