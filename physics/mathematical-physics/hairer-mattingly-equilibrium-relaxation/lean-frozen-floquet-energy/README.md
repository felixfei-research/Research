# The positive frozen Floquet energy

This supplement proves the frozen, finite-dimensional Floquet construction
of Part III, §4, equations (16)–(18) of [the manuscript](../proof.md). It
uses the actual diagonal-weight symplectic block
\(J_\Omega=[0,\Omega;-\Omega,0]\) on the real Euclidean position and
momentum variables, with positive weights \(\Omega_i\le\Lambda\). Its
inverse, skew symmetry, and operator norm bound follow from the literal
coordinate formulas.

At fixed amplitude the inputs are the fundamental solution of the
angular equation with period \(P=2\pi\), the continuous periodic
self-adjoint coefficient \(B\) bounded by \(C\), and the positive
coercivity of its phase average. The near-identity principal real
logarithm is verified by its convergent series and by exponentiating it
back to the actual monodromy. After exact cancellation of the left
\(J_\Omega\), the symmetric effective Hessian differs from the phase
average by at most \(4C\rho\), where
\[
\rho=\frac{\Lambda C P}{\omega}
        \exp\!\left(\frac{\Lambda C P}{\omega}\right).
\]
For the stated smallness/coercivity gap this gives a positive quadratic
energy in the actual periodic invertible Floquet coordinates, exactly
conserved by the frozen orbits.

This supplement does not derive the original phase-dependent Hessian from
the nonlinear chart, prove amplitude derivative bounds, or prove any
spectral, semigroup, or relaxation result.

With Lean 4.24.0 and prepared dependencies listed in
`DEPENDENCIES.txt`:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh /absolute/path/to/.lake/packages
```

The runner builds in disposable scratch and prints the theorem
statements and axioms.
