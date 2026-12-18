# Branching Brownian angular integrability: the divergent critical test

`BBMAngular.bbm_divergent_critical_test_all_open` formalizes the divergent half of Theorem 2 in [Sharp angular integrability for the derivative martingale of branching Brownian motion](https://github.com/felixfei-research/Research/blob/e99a0bc41cbd89d1ce6f638b10b85618f7f0fffd/mathematics/probability/branching-brownian-angular-integrability/proof.md#the-divergent-critical-test). In dimension (d\ge3), with (p_*=(d-1)/(d-2)), divergence of the stated integral test implies almost-sure divergence of the critical Orlicz integral on every nonempty open angular set, simultaneously.

The proof changes variables in the critical test, derives the radial-to-cap exponential multiplier and the cap integral lower bound, and transports the one-center differentiation estimate over rotations. It applies the actual measurable selected mark law to the random center and radius, and uses a countable basis to obtain simultaneous divergence. The exact public finite descendant split is reused to derive selected-subtree domination from the original additive and derivative limits, rather than assuming the domination inequality.

The inputs are the cited divergent radial crossing theorem in selected-mark form, the strong branching product law and finite descendant limits, the nonnegative jointly measurable and rotationally covariant derivative-density laws, angular differentiation and positivity for almost every fixed center, and the usual angular cap-volume estimate. The angular space uses geodesic distance and invariant surface measure for the spherical application. The package does not construct branching Brownian motion or the derivative martingale, prove the external crossing or differentiation theorems, or treat the convergent half of Theorem 2.

## Prepared replay

Use official Lean 4.24.0 with the pinned dependency artifacts. Supply the exact preceding public `lean/BranchingAngular.lean` from the manuscript commit above and a prepared Lake project whose dependency checkouts and compiled artifacts match `lake-manifest.json`.

```sh
./verify.sh /path/to/BranchingAngular.lean /path/to/prepared-lake-project
```

The verifier checks source and dependency pins, compiles into scratch, and audits the original descendant theorem and the all-open endpoint.
