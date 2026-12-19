# The right-strip marked Airy limit at the critical Ginibre wall

This Lean companion verifies the critical-wall right-strip estimate and Laplace-functional limit of §4 (p. 6) of the accompanying paper. It uses the original normalized wall-conditioned complex Ginibre law, wall location $a=\sqrt{2}$, and physical coordinates $u=N(\operatorname{Re}z-a)$ and $v=N^{2/3}(\operatorname{Im}z-\sqrt{2})$.

- `edgeCritical_strip_actual_noescape` bounds the actual finite-law probability of any particle outside a suitably large bounded window of the fixed strip $u\ge0$, $v\ge s$, eventually in matrix size.
- `edgeCritical_actual_ginibre_marked_Airy_strip_Laplace` proves that, for every measurable nonnegative test supported in that strip, the original normalized Laplace functionals and the limiting marked Airy Fredholm series on the canonical growing boxes have a common limit.

The Hermite right-tail derivative/position estimate is derived here from the actual eigenmode equation and a smooth cutoff. Adjoint Duhamel and the Gaussian factor turn this into a vanishing integrated diagonal error. Only the classical **unmarked** scaled Hermite projection, Airy kernel and trace/tail inputs, and density of the smooth negative spectral-cutoff limits from the critical compact companion, are assumed. The earlier supercritical strip companion supplies common finite count, box and expectation identities, not a critical tail estimate. The endpoint is a growing-box characterization; it does not construct a single unbounded Fredholm operator, prove weak topology of point processes, or prove the Tracy–Widom maximum or its mark.

## Reproduction

With Lean 4.24.0 (commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) on `PATH`, prepare the nine clean locked dependency checkouts and their compiled libraries from the neighboring `lean-exact-wall-probability/lake-manifest.json` (Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`). From a checkout of this paper directory, run `sh lean-critical-whole-strip/verify-critical-strip.sh`. `DEPENDENCY_ROOT` can specify an independent prepared checkout/cache. The verifier checks the exact lock, dependency revisions and source hashes, runs the source closure into disposable local output, and audits the endpoints. It does not update any dependency or edit a checkout.

The script uses incumbent proof files from the four published bulk, compact Airy, supercritical strip and critical compact siblings. It requires no unpublished source.
