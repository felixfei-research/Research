# Weak convergence of the Ginibre bulk wall process on compact windows

For each fixed wall position a ≥ √2 and interior tangential location y₀² < 2,
the conditioned, physically rescaled finite Ginibre configuration restricted
to any compact window converges in law to the actual restriction of a common
determinantal reference process. The kernel is the literal Eq. (2) of the
[manuscript](../proof.md), with its optional physical chart phase. The laws
are laws of finite counting measures in the ordinary weak topology and its
Borel sigma-field. The result is on every fixed compact window; it does not
assert convergence in a separately constructed vague topology on the whole
half-plane.

The proof constructs the kernel as the Gram kernel of the explicit band
Fourier feature. Its normal factor is
sqrt(2(a−p)) exp(−(a−p)u) at momentum p, so this is not a sine process with
independent, frequency-blind marks. The feature is an isometry on the
momentum band and has finite local squared integral. For window convergence,
the proof uses the normalized finite Ginibre density, exact compact Laplace
limits, a derived count bound, and compact approximation of all bounded
continuous tests. The same reference probability law is used for all
windows.

The two named classical inputs are the unitary one-dimensional
Fourier–Plancherel identity for L¹∩L² sections and the generic
Macchi–Soshnikov projection-DPP existence and generating-functional theorem
in its isometric-feature form. For the latter see [Hough–Krishnapur–Peres–Virág,
Theorem 22](https://doi.org/10.1214/154957806000000078). No part of the
conditioned Ginibre convergence is an input. The formalization checks the
projection isometry, local feature square integrability, the exact kernel,
and the weak convergence from these independent classical inputs.

Main theorem: `GinibreWall.bulkActual_ginibre_converges_on_compact_windows`.

## Replay

Run `sh verify-bulk-dpp-weak.sh` with Lean 4.24.0
(`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and the prepared packages from
the neighboring `lean-exact-wall-probability/lake-manifest.json`, including
Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.
Set `DEPENDENCY_ROOT` if the packages are not at their default path.
The verifier checks exact neighboring provider sources and builds into
disposable scratch.

The weak-strip provider is pinned at public commit
`9e4dfaf0dec10e0195f87e1b2b7afd9e9d29d6c8`; its reusable count-measure
topology and compact approximation results do not impose an edge limit on
the bulk reference.
