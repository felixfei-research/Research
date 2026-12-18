# The semidisk's first mode attains the midpoint peak heat flux

This Lean supplement proves the sharp **semidisk model attainment** assertion in the [paper](../proof.md), §“Sharp constant and equality.” For every radius `R>0`, the constructed first positive Bessel zero `j` gives the first Dirichlet Rayleigh eigenvalue `k²=(j/R)²`, with actual smooth Cartesian compactly supported test functions. The positive model is normalized in Cartesian Lebesgue `L²` by a polar change of variables and the proved Bessel norm identity. Its classical Helmholtz and weak eigen-equations are checked, and explicit smooth compactly supported approximants converge in joint mass and gradient norm.

The normalized inward normal derivative is bounded by its midpoint value on both the diameter and the circular arc. Near the midpoint, every strictly lower threshold is exceeded on a subinterval of positive length. Dividing by `k²` yields the published `1/(√π·j·|J₀(j)|)`. The endpoint is `SemidiskModel.actual_semidisk_first_mode_attainment`, with separate form-closure and positive-length midpoint audits. This does **not** prove the universal sharp bound for all convex domains or its uniqueness/equality statement among domains. It does not assert a corner normal derivative.

## Replay

Use Lean 4.24.0 and an already prepared pinned dependency cache. The runner checks and builds the exact compact-angle differentiation lemma and its imports from the neighboring [Virasoro supplement at the immutable public baseline](https://github.com/felixfei-research/Research/tree/0d91323c50b552a8d9225295bd442916fecef0ae/mathematics/geometry/virasoro-bott-fractional-distance-two-thresholds/lean-subcritical-distance-equality/), then this supplement in disposable scratch. The earlier [semidisk comparison](../lean/) is untouched. The runner makes no downloads and does not modify the supplied cache.

    LEAN_PACKAGES=/path/to/.lake/packages LEAN_BIN=/path/to/lean bash verify.sh

When reviewing detached files, `VIRASORO_ROOT` may point to byte-identical public prerequisite directories. This is direct Lean replay with prepared dependencies, not a clean Lake bootstrap.
