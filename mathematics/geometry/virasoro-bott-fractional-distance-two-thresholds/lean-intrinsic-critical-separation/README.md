# Critical point separation for intrinsic Virasoro–Bott distance

This supplement proves the point-separation statement for every
real (s ge 3/2) in the [Virasoro–Bott distance theorem](../proof.md#a-critical-estimate-for-the-center).
It uses the independently defined intrinsic length infimum on
the embedded circle with a real Bott coordinate. The endpoints
are orientation-preserving smooth circle diffeomorphisms, in
the angular-chart formulation of the sibling intrinsic
distance supplement, with arbitrary real central coordinates.

The critical Fourier energy and Bott identities from
`lean-critical-center/` are applied to the actual velocity
and log-Jacobian of each jointly smooth path leg. Smooth time
clamping, genuine smooth parametric inverses, and periodic
quotients provide the local jets. On a closed leg, bounds on
the third spatial derivative imply summable Fourier
majorants and continuity of the actual norms. The formula
for the right central velocity is recovered as the time
derivative of the central coordinate minus the original
Bott drift. The resulting real-speed integral is proved
equal to the original extended-real length integral.

The critical differential comparison starts from the
actual, possibly nonzero, log-Jacobian energy at the start
of each leg. An induction through the joined legs estimates
the total center change. Right translation reduces
equal-projection endpoints to zero initial log-Jacobian;
the deck shift does not change the cocycle correction.
For unequal projections, the checked distance estimate
from moving an evaluated point bounds the Bott distance
below. Monotonicity of the literal Fourier weights reaches
all (sge3/2).

`IntrinsicCriticalPhysicalLeg.lean` extracts the paired
drift step of the existing `WholePath.lean` proof
(`motion_center_identity`, by Felix Dongting Fei) as
an independently reusable identity. All predecessor source
blobs are pinned in `PUBLIC-DEPENDENCIES.tsv`. The
result adds no Fourier summability or path regularity
premise beyond the existing intrinsic jointly smooth path
definition. It does not assert equivalence with a separate
Fréchet mapping-space definition, the low-index vanishing
claim, or a proof of the whole paper.

Run with official Lean 4.24.0 and a prepared matching Mathlib
cache:

    LEAN_BIN=/path/to/lean ./verify.sh /path/to/.lake/packages /path/to/manuscript-directory

The runner verifies the pinned public sibling source blobs
and compiles them and this supplement in disposable scratch.
