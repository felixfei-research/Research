# Lean certificate: unique active-mode thermal maximizers

This formalizes the first, scalar optimizer conclusion of the [paper](../proof.md), Part II, §1, and the matched switch construction of Part I, §5. For each nonidentity phase-insensitive active mode with positive finite gain `h` and vacuum output mean `e ≥ max(0,h−1)`, the actual ratio `Gq(h·n+e)/Gp(n)` has a unique maximum over `n ≥ 0` for `1 ≤ p < q ≤ ∞`.

For finite `1 < p < q`, the optimizer is strictly positive. The proof establishes the loss derivative crossing, conjugate-exponent transfer to amplification, continuous matching at a switch for simultaneous loss and amplification, and comparison of the actual product of scalar ratios. At `p = 1` it verifies the vacuum, and for `1 < p < q = ∞` it verifies the explicit base `r = (1−h/(e+1))^(1/(p−1))`. The unified endpoint is `ThermalScalar.phase_insensitive_active_scalar_optimizers`.

This certificate concerns thermal scalar profiles. It does not establish the induced norm on arbitrary Schatten operators, Gaussian displacement rigidity, identity-spectator equality, or operator extremizer classification.

## Prepared-cache replay

Use Lean 4.24.0 and a trusted prepared dependency cache at the revisions in `DEPENDENCIES.txt`. Run:

```sh
LEAN_BIN=/path/to/lean bash verify.sh /path/to/.lake/packages
```

The verifier checks pinned source bytes and dependencies, compiles into disposable scratch, and checks nine named axiom reports. It neither downloads nor modifies dependencies.
