# Parameter derivatives of finite-chain breather tails

This is the parameter-derivative estimate in Part III, §2, equation (5)
of [the manuscript](../proof.md). For the continued nonlinear breather
on a finite path with center (c), each off-center profile's parameter
derivative has (C^2) phase norm (O(\varepsilon^{|j-c|-1})) as
(\varepsilon\downarrow0). The norm is the sum of uniform norms of
the phase profile and its first two phase derivatives. The proof applies
to both sides and preserves the degree-one endpoints of the physical
chain.

The local implicit-function continuation is an input: the normalized
frequency and profiles approach the uncoupled oscillator, the profiles
satisfy the physical nonlinear equation, and the parameter tangents are
the pointwise derivatives of the phase jets. Local boundedness of the
frequency derivative term and the center tangent, supplied by the
manuscript's (C^1) chart, is explicit. The proof differentiates the
pinning term even at zero, retains the (2\nu\nu'v_j'') term, derives the
inhomogeneous estimates using the earlier amplitude tails, and obtains
the C² bound using the original Neumann–Dirichlet inverse. It does not
construct the implicit-function branch or formalize the Floquet or
spectral conclusions.

With Lean 4.24.0 and the prepared dependencies listed in
`DEPENDENCIES.txt`, run:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh /absolute/path/to/.lake/packages
```

The runner checks the exact published sibling
`../lean-finite-breather-tails/HairerBreather.lean`
(blob `b3be62b6e6bbc0f0f73ab12bccb3f80146968ded` at
`7b6bc2dcd5935bb428724550daf75b571eff1877`), builds into disposable
scratch, and prints the main theorem statement and its axiom audit.
