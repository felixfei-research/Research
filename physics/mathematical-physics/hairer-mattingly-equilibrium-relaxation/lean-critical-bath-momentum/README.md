# Critical breather momenta at the two baths

This supplement verifies the physical limiting bath momentum and variance
in Part IV, equation (S1) of [the manuscript](../proof.md). It uses the
actual even, half-antisymmetric breather branch and its finite-path
\(C^2\) continuation assumptions from Part III. The exact bath momentum
is \(\omega A\,\partial_\theta v_b\) with
\(\omega=\nu(\varepsilon)A^{k-1}\). The theorem proves uniform convergence
over a full cycle, extending the quarter profiles by their actual
symmetries. At the critical exponent the nearer limit is the manuscript's
\(\nu_*w_n'\); a farther bath has zero limit.

The actual phase mean and limiting mean are zero. The squared momentum
means converge to the exact average in (S1), with positive limit precisely
at the nearer baths. The period normalization is \(2\pi\) when the quarter
has length \(\pi/2\). The parity audit identifies both nearer baths when
the site count is odd and only the left one for the manuscript's selected
centre when the site count is even. This does not prove the spectral
inclusion of Theorem S, nor construct the implicit-function branch.

With Lean 4.24.0 and the prepared dependencies listed in
`DEPENDENCIES.txt`:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh /absolute/path/to/.lake/packages
```

The runner checks the exact published sibling
`../lean-finite-breather-tails/HairerBreather.lean`
(blob `b3be62b6e6bbc0f0f73ab12bccb3f80146968ded` at
`6548742bc92dacea48e29dffa683841479af22fc`), builds in disposable scratch,
and prints the theorem statements and axiom audit.
