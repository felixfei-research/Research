# Uniform separation of Bose–Hubbard winding sectors

A Lean formalization of the winding-radius inequality in
[Uniform separation of winding sectors](../proof.md#uniform-separation-of-winding-sectors).
Under the open-chain trace and positive-kernel transfer inputs below, the main
theorem `BoseWinding.actual_uniform_winding_spectral_separation` gives one
`κ > 0` such that `r(w) ≤ exp(−κ/2) r(0)` for every integer `w ≠ 0`.

The finite occupation Hamiltonians are the real open nearest-neighbor matrices
with the actual square-root ladder amplitudes. The formal proof constructs the
compressed endpoint shift, proves its contraction and the exact exponential
trace similarity, and identifies the tilted Hermitian part with the physical
Hamiltonian at `J cosh κ`. It derives the secant bound for the partition
function, the uniform small tilt, reversal of the two charges, the charged
trace estimate, and the comparison of sector rates. The supplied operator
limits are converted to scalar Perron limits with the genuine `L` and `L−2`
exponents, including the positive `r(w)⁻²` factor.

The external inputs are the **general finite-dimensional trace inequality**
from Lie's product formula and Schatten Hölder, **ordinary** finite-volume
partition positivity/convexity and the volume bound, the charged and uncharged
cutoff trace limits, and the stated bond-history partition and endpoint
identities with positive Perron overlaps and operator-power limits within
each sector. The bond-history integral kernels, their compact positivity
theorem and the trace limits are not constructed here. No separation between
sector radii is assumed. This supplement does not formalize the subsequent
Gibbs-limit, clustering or analytic-pressure theorem.

The exact provider is [WindingTilt.lean](../lean/WindingTilt.lean), blob
`0118dc61dcadf382842d9f8f213116a5fcc0fe66`; it is not copied. The toolchain and
transitive dependency manifest are those of the existing Lean supplement.
Using their pinned package/cache directory, run:

```sh
LEAN_BIN=/path/to/lean bash verify.sh /path/to/.lake/packages ..
```
