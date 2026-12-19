# Weak convergence on a whole Ginibre edge strip

For each fixed wall position a ≥ √2 and each real s, the finite point
configuration on u ≥ 0, v ≥ s converges in law to the marked Airy configuration
on that right strip. This is the whole-strip part of Theorem 1 of the
[manuscript](../proof.md). The coordinates are u = N(Re z − a) and
v = N^(2/3)(Im z − √2). The Airy coordinate is √2 v, with independent
rate-2a exponential marks u.

The state is the finite counting measure, with its usual weak topology as a
finite measure and with the associated Borel measurable structure. The finite
law is the pushforward of the normalized conditioned density in the physical
chart. The reference law uses the classical unmarked Airy strip heights and a
product of normalized exponential laws. Weighted product integration
identifies the full-strip Laplace functional. A constant test approaching
zero bounds the total count. This and the strip no-escape estimates give
compact sets of finite counting measures that contain almost all the law.
On these sets, the Laplace tests determine all bounded continuous observables
by Stone–Weierstrass with globally bounded approximants.

The explicit external inputs are the unmarked Hermite/Airy and strip inputs
used by the preceding formalizations, together with the classical unmarked
Airy strip description (the bounded weighted determinant law, the a.e. finite
distinct height list above the cutoff, and the stated unmarked maximum
identities). There is no marked convergence or tightness hypothesis. The
result is for each fixed right strip, not the construction and vague weak
convergence of the locally finite bulk DPP on the whole half-plane.

Main theorem: `GinibreWall.edgeActual_ginibre_marked_Airy_strip_weak`.

## Replay

Run `sh verify-weak-strip.sh` with Lean 4.24.0
(`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and the prepared packages from
the neighboring `lean-exact-wall-probability/lake-manifest.json`, including
Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.
Set `DEPENDENCY_ROOT` if the packages are not at their default path.
The verifier copies exact neighboring provider sources and builds into
disposable scratch.

The neighboring joint-maximum provider is pinned at public commit
`51f58714f1c4c3f1142a8fbeae7df9c596a5ec9d`.
