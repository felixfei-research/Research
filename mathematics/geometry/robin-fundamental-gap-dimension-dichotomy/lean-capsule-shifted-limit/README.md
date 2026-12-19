# The shifted Robin limit on thin capsules

This supplement formalizes [Eq. (1) and the capsule interval
comparison](../proof.md#thin-capsules-and-the-interval-comparison).
It proves the shifted spectral limit at each fixed min–max index,
with the original diameter and transverse subtraction. The effective
endpoint parameter is exactly βωₙ/(2ωₙ₋₁), strictly between zero and β
for positive β. At the first two indices this gives a strict reversal
of interval comparison for sufficiently thin capsules.

In the manuscript, the transverse dimension is d = n − 1. In these
sources, `CrossSection d` has dimension `crossDimension d = d + 1`;
the index starts at zero. Accordingly the physical measure is
ε raised to minus the actual transverse dimension, times Euclidean
volume. The strip change of variables is proved directly from Haar
scaling: its determinant is (1 − 2ε/D) times ε raised to the
transverse dimension. Fubini and the unit-ball mode's unit L² norm
then give normalized strip mass (1 − 2ε/D) times the profile mass.
The hemisphere cap bulk measure scales by one additional power of ε;
the free hemisphere trace has the transverse-dimension scaling.
The shifted forms subtract the unit-ball ground value at Robin
parameter εβ divided by ε² (the usual unit-ball weak spectral
identification is an input). The filter theorem binds the same D
and unit-ball ground branch for every sequence.

The diameter of the Minkowski capsule is proved directly. Euclidean
volume of the unit cap is half the full ball's volume, using a
volume-preserving coordinate split and vertical slicing. The tested
weak equation of the transverse mode gives its first-order coefficient.
In the cap, the seam average and the remainder are split in the
actual bulk and trace terms; the lower cap energy estimate follows
from the trace bound and Young's inequality. The strip and cap
coercive estimate yields the small strip remainder, bounded seam
means, negligible cap masses, and convergence of the projected
Rayleigh terms for arbitrary normalized, bounded-energy sequences.
The upper bound uses the same transverse mode throughout the strip
and extends it with the fixed endpoint values in the caps. These
estimates give the two min–max bounds and the positive-thickness
filter limit, rather than assuming spectral convergence.

Inputs are the physical Sobolev strip/cap decomposition, the
orthogonal transverse spectral gap, the named Poincaré and trace
estimates on the unit cap and strip, weak graph identities and the
fixed-index min–max principle. The physical projection and lifts are
specified at their original coordinates. The interval comparison
uses the checked sibling classical gap and the standard weak
interval-form/classical-mode identification. This supplement does
not construct the underlying Robin operator or prove smooth
approximation of the capsule, and does not claim the planar
uniform lower bound or the full smooth-domain statement of Theorem 2.

Use official Lean 4.24.0 and the pinned prepared Mathlib cache:

    LEAN_BIN=/path/to/lean ./verify.sh /path/to/.lake/packages /path/to/manuscript-directory

The runner verifies the unchanged sibling interval sources and
compiles into disposable scratch.
