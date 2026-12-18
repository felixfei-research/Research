# Intrinsic embedded-circle Virasoro–Bott distance

For actual orientation-preserving smooth maps of the embedded unit circle
with smooth inverse, this Lean development defines separate intrinsic base
and Bott length infima on finite piecewise-smooth paths, and identifies them
with the preceding lift-model infima. In particular the intrinsic infima
are equal for `0 ≤ s < 3/2` at arbitrary real central endpoints. The path
class requires jointly smooth real/imaginary extensions of angular
pullbacks on each closed leg, not diffeomorphic extensions beyond its
endpoints. It does not formalize abstract Fréchet mapping-space smoothness
or low-index vanishing of the base distance.

The proof constructs real angles and inverse angles, verifies intrinsic
angular velocity and log Jacobian in both length functionals, adjusts deck
coordinates at each junction, and projects back to the actual circle.
Smooth inverse extensions in the reverse direction are obtained by the
finite-dimensional inverse function theorem and a smooth partition of
unity. The Bott expression descends by periodicity.

Pinned predecessor sources are identified by Git blob in `UPSTREAM.tsv`
(official `felixfei-research/Research@fa2558c1b1943c5365b87dbb6ebf9e21503ca907`,
`mathematics/geometry/virasoro-bott-fractional-distance-two-thresholds`).
With the official pinned Lean 4.24.0 and an already prepared matching
nine-package dependency cache, a fully fresh proof-output replay is:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh \
  /absolute/path/to/official/virasoro-bott-fractional-distance-two-thresholds \
  /absolute/path/to/.lake/packages
```

The runner writes only to isolated temporary proof output and neither
fetches nor modifies the official sources or dependency cache. The author
checked the 22 new ordered proof modules and named audit using pinned,
previously built predecessor artifacts; this is distinct from exercising
the full fresh-output runner on every predecessor.
