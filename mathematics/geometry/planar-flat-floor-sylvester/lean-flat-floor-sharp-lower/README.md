# Lean proof of the flat-floor Sylvester lower bound (Part I)

[Part I of the manuscript](https://github.com/felixfei-research/Research/blob/f564435603025748e0dd50d060536639fc8f3b09/mathematics/geometry/planar-flat-floor-sylvester/proof.md#part-i-the-triangle-lower-bound-with-an-arbitrary-planar-floor)
proves the bound for compact convex planar bodies meeting a supporting line in
a nondegenerate floor segment. The checked endpoint is
`SylvesterTriangle.original_flat_floor_sharp` in `SylvesterFlatFloorPartI.lean`.

For the actual iid uniform sample and the frontier of the convex hull with the
floor adjoined, the success probability is at least
`2^m / (m! (m+1)!)` for every sample size `m`. For every `m ≥ 2`, equality
holds exactly for triangles based on the floor. The supporting-line hypothesis
is written using the signed two-dimensional determinant, with either orientation
allowed. No restriction on overhang is imposed. The proof includes an affine
normalization, measurable frontier events, the exact highest-point/label
recurrence, cap area comparison, and triangle rigidity and attainment. The
width comparison uses elementary concave secants instead of invoking planar
Brunn–Minkowski. This is the anchored problem, not the ordinary unanchored
Sylvester problem or a square upper bound.

## Replay

Use Lean 4.24.0 and the nine matching clean Git dependency checkouts listed in
`lake-manifest.json`. Prepare their compiled library caches, except for the
locked but unused `Cli` checkout, which needs only its source pin. The lock bytes come from the existing
`lean-flat-floor-quantitative/` supplement; no modules from that supplement
are required. Run:

```bash
SYLVESTER_PACKAGES_DIR=/path/to/prepared/.lake/packages \
  SYLVESTER_LEAN=/path/to/lean ./verify-flat-floor-part-i.sh
```

The script checks source hashes, the compiler revision, and the dependency
checkouts. It compiles only this package in a disposable directory and checks
the final named statements for standard axioms. It does not run Lake, download
dependencies, edit the checkout, or rebuild the dependency cache.
