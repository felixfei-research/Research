# Smooth strictly convex Robin interval reversal

This supplement checks the strict comparison in [Theorem 2](../proof.md#thin-capsules-and-the-interval-comparison)
on a concrete smoothing of the capsules in Eq. (1), with fixed
positive finite Robin parameter and the same diameter as the
comparison interval. The ambient space has dimension d + 2 in the
source, so it includes every physical dimension at least two.

For each fixed capsule choose a closed ellipsoid with axial radius
s = D/2 − ε and transverse radius δ = s/(n+1), and add the open
radius-ε ball. The source proves exact diameter D, openness,
nonemptiness, strict convexity of the closure, and a geometric
sandwich by the original capsule and its (1 + δ/ε) dilation.
The approximants are an explicit alternative to rotational
support-function smoothing. The local C∞ boundary description uses
the classical exterior parallel-body theorem for regular positively
curved quadratic sublevels, separately named
`QuadraticParallelBodyRegularity`; the required positive quadratic
directions and regular radial derivative are proved here.
One classical proof uses the spherical support parametrization:
the ellipsoid's support is the norm of the transpose of its inverse
defining linear map applied to the normal; adding ε times Euclidean
norm makes the tangent derivative of the normal parametrization
positive definite. See Rolf Schneider, *Convex Bodies: The Brunn–Minkowski
Theory*, 2nd ed., §§2.5 and 3.1, for support parametrizations and
parallel bodies.

The sandwich proves pointwise convergence of the convex radial
gauges. Two-sided secants give convergence of every coordinate
derivative at common differentiability points. The physical
mass, gradient/Robin trace, and adjoint coefficients on the common
radial chart are supplied as uniformly bounded continuous functions
of this gauge and its first derivatives, with their actual L² norm
identities. Dominated convergence, the fixed-chart compact
embedding/coercivity, and the two min–max arguments yield convergence
of the first two physical eigenvalues. Their limit values are linked
to the same weak Robin forms on the fixed capsule. The effective
interval's strict parameter comparison then gives the actual strict
reversal at one rounded domain, with β unchanged.

Inputs include the previously verified shifted-capsule package's
explicit weak form and min–max interfaces, the fixed radial
H¹ pullback and volume/surface change-of-variables formulas,
almost-everywhere differentiability of the gauges at the chart
evaluation points, the boundary trace and compact embedding on the
reference graph, and the identified physical spectral frames.
These raw operator/geometry interfaces are not independently
constructed here. Neither spectral convergence nor the final
strict gap is an input. This supplement does not prove the planar
uniform lower bound or the higher-dimensional infimum claim in
Theorem 1.

Use the official Lean 4.24.0 and pinned prepared Mathlib cache:

    LEAN_BIN=/path/to/lean ./verify.sh /path/to/.lake/packages /path/to/manuscript-directory

The runner checks the exact public sibling source blobs and compiles
in disposable scratch.
