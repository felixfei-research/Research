# The actual negative flat integral

Lean verification of the corresponding proof steps in [the manuscript](../oseen-frank-radial-hedgehog.tex).

Verifies the true angular averages of the polynomial profiles, the real trigonometric middle and final mean bounds, the middle interval bound, and the strictly negative upper limit −103/200 for the three-segment construction in the manuscript.

The original Taylor tail inequalities and middle interval integrability are external inputs to this cut; the physical spherical recovery, finite-frequency construction, energy comparison, and instability theorem are not formalized here.

Replay using Lean 4.24.0 and Mathlib at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:

```sh
lake env lean -o OseenFlatActualMoments.olean OseenFlatActualMoments.lean
lake env lean -o OseenFlatActualSign.olean OseenFlatActualSign.lean
```

[Verified statements and exact source hashes](native-audit.json).
