# Smooth strictly convex Robin gap collapse at fixed diameter

This supplement verifies the smoothing and spectral transfer in the
[higher-dimensional branch of Theorem 1](../proof.md#exponential-gap-collapse-in-dimensions-at-least-three).
For each dimension at least three and each fixed positive diameter and
Robin parameter, it transfers the exponential gap bound from the
original thin polytopes to explicit exponential-wall domains, with
diameter normalized exactly. It also gives arbitrarily small gaps on
that smooth family.

The cut cube is identified with its actual affine inequalities. The
exponential approximation is sandwiched between two positive
homothetic copies and its defining function is smooth, strictly convex,
and has nonzero radial derivative on its level-one boundary. These
give the claimed regular strictly convex domains by the usual
regular-level theorem. The proof checks the positive directional
second derivatives, diameter convergence and normalization, the
radial gauge limit, and derivative convergence at points of
differentiability by convex secants.

The spectral step uses the common radial pullback of the physical
Robin graph forms. The supplied chart data identify the actual
volume, gradient and boundary trace terms with their matrix
multipliers; their bounded almost-everywhere matrix readouts use the
usual radial Jacobian formulas and almost-everywhere differentiability.
The fixed reference graph uses the compact Sobolev embeddings and
standard first- and second-index min–max. The proof derives the strong
multiplier limits, weak-gradient lower bound and finite-frame upper
bound, then proves convergence at each of those two indices. Neither
spectral convergence nor the smooth-domain gap estimate is input.
The original thin-polytope form and dilation inputs are those of the
unchanged sibling supplement. The radial Sobolev pullback construction
and Jacobian/trace identifications are not reproved here. The uniform
planar bound and Theorem 2 are not part of this package.

Use official Lean 4.24.0 and the pinned prepared Mathlib cache:

    LEAN_BIN=/path/to/lean ./verify.sh /path/to/.lake/packages /path/to/manuscript-directory

The runner checks the 13 unchanged sibling modules by Git blob ID
and builds in disposable scratch.
