# Positive-pair obstruction beyond the Hardy boundary

This Lean supplement formalizes the deterministic positive-pair obstruction in Theorem 2 of [Mueller–Tribe Second-Moment Boundary](https://github.com/felixfei-research/Research/blob/e94018831e1ea9dba09326ebe096dc72fc325256/mathematics/probability/mueller-tribe-second-moment-boundary/proof.md), equations (11)–(12). The integrated compact-test pair equation is the input. The formalization derives the compact-cutoff comparison (12) from spatial mollification, then proves nonexistence of a locally finite positive pair law for the specified annular trial, rather than taking comparison or divergence as a premise.

The proof uses orthonormal center/relative coordinates, the coefficient κ²/2^(p/2), a normalized dilated product trial, the actual bounded truncation, its Rayleigh lower bound, and the three-part Dirichlet heat comparison. The annular argument covers p > 2 with positive potential form and p = 2 when the stated strict annular kinetic/potential inequality holds. The endpoint applies to a compact initial cutoff having positive pair mass and a nonnegative terminal test with positive integral.

The supplied independent analytic inputs are the existence and compact-test limit of normalized smooth approximate identities, the joint compact regularity of the mollified weak equation (joint value and Laplacian continuity and a locally uniform integrable time modulus), the scalar parabolic maximum principle at that regularity, and standard bounded-potential Dirichlet heat and spectral identities. The latter specify positivity of the free kernel on the relevant compacts, nonnegative-potential kernel domination, the kernel composition, and the spectral measure and form identities of the actual normalized trial. A Lipschitz bound for the bounded truncation and the normalized annular trial (including the strict p = 2 trial furnished by the sharp Hardy inequality in the manuscript) are also supplied. The supplement does not construct the stochastic process, derive the Itô pair equation, prove those analytic inputs, or identify an unconditional stochastic nonexistence theorem.

## Verify

Use Lean 4.24.0 with built Mathlib dependencies at the revisions in `lake-manifest.json`. Pass the package directory and the paper's exact original `lean/` provider directory (at the commit above):

```sh
bash verify.sh /path/to/.lake/packages /path/to/paper/lean
```

The verifier checks the provider blob and source checksums, compiles in a fresh temporary directory, and prints the three theorem signatures and their axiom audits.

The dominated differentiation argument in `MuellerMollifierDerivative.lean` adapts the Mathlib proof identified in the source notice. `LICENSE-APACHE` accompanies that adapted material.
