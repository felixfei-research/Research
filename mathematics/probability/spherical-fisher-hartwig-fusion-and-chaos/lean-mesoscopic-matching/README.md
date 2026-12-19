# Spherical Fisher–Hartwig asymptotics at growing separation

This supplement proves the growing-separation branch of Equation (1) and
the large-distance coefficient in Equation (3) of the accompanying paper.
The formal model defines the spherical Vandermonde ensemble using a
spherical surface probability measure and uses stereographic charge
locations, the physical chord distance, and the cap-normalized monomial
determinants.

- `FHActual.mesoscopic_explicit_constant_without_overlap`: for growing
  separation at least `(log N)^12` and small compared with `sqrt N`, the
  normalized moment tends to one with the explicit constant. The
  separated-charge input is the uniform physical estimate and the
  one-charge limit from Keleş–Lambert
  ([Theorem 1.2 and Lemma 6.2](https://arxiv.org/html/2612.26791v1)).
  This theorem does not assume or prove Equation (9).
- `FHActual.spherical_fh_large_distance_and_mesoscopic`: obtains the
  Equation (3) asymptotic of the actual regularized profile and the same
  growing-separation branch normalized by that profile. It assumes the
  original uniform intermediate comparison, Equation (9), and positivity
  of the regularized profile and determinants as specified in the
  theorem. The matching scales and the asymptotic comparison are proved;
  Equation (9) and the determinant existence theory are not.

The complement of the growing-separation range in Equation (1),
microscopic fusion, charge collapse, and the multiplicative-chaos limit
are not covered.

Run `LEAN_BIN=/path/to/lean ./verify.sh /path/to/.lake/packages` with the
official Lean 4.24.0 toolchain and the pinned, prebuilt dependency cache.
The script checks the source hashes, builds in a fresh directory, and
checks the theorem statements and their axiom dependencies.
