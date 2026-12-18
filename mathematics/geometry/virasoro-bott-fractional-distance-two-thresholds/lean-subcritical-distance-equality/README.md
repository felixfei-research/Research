# Virasoro–Bott and base distance equality for piecewise-C¹ lift coordinates

This Lean supplement proves the subcritical distance equality corresponding to the [paper](../proof.md) in a concrete piecewise-C¹ periodic lift coordinate model. The theorem `VirasoroDistance.actual_circle_distance_equality` identifies the two length infima for all smooth degree-one increasing diffeomorphism lift classes modulo full turns, arbitrary real centers, and `0 ≤ s < 3/2`.

Both sides range over finitely glued periodic lift charts with smooth spatial diffeomorphism slices. On each closed leg, the lifts, their time derivatives, and the log-Jacobian and its two first partial derivatives are jointly continuous; the central coordinate and its time derivative are continuous. Time derivatives are required to be classical on the interior of each leg. Lengths use the inhomogeneous Fourier norm. The central velocity is the original Bott right-translation coordinate (Eq. (1)). Infinite Fourier norm contributes infinite speed. The proof constructs horizontal lifts by integrating the actual central drift. Its short central corrections are the paper's three-leg Fourier loops, right-composed with the final diffeomorphism; the Eulerian speed and Bott velocity are proved unchanged through the cocycle derivative. No path lift or shortening is supplied as an assumption.

This proves the intermediate distance equality (and its coordinate identity throughout the subcritical range), not an identification of these infima with the paper's piecewise-smooth diffeomorphism-group path-class infima, base-group vanishing for `s ≤ 1/2`, the behavior beyond this subcritical model, or the full Virasoro–Bott theorem.

The endpoint `VirasoroDistance.actual_intermediate_central_fibers` also proves that for `1/2 < s < 3/2` the zero-distance classes are exactly the central fibers of this coordinate model. The proof uses absolute convergence and pointwise Fourier reconstruction to bound motion of an evaluated point by path length. Distinct projected lift classes are thereby separated without assuming an external base-distance separation theorem.

## Replay

Use Lean 4.24.0 with an already prepared pinned dependency cache. The runner verifies the existing sources `../lean-critical-center/TransportGeometry.lean`, `../lean-central-collapse/VirasoroCollapse.lean`, dependency manifest, and Lean selector against the public [immutable baseline](https://github.com/felixfei-research/Research/tree/36fefe9f36cb6257794b11ebb3751e29dffb5d73/). It builds those two inputs and this supplement in disposable scratch, and checks eight named kernel audits. The command performs no downloads or writes to the supplied package cache.

    LEAN_PACKAGES=/path/to/.lake/packages LEAN_BIN=/path/to/lean bash verify.sh

For a detached review, `VIR_CRITICAL_DIR` and `VIR_COLLAPSE_DIR` may designate byte-identical source directories. The runner uses direct Lean and requires prepared Mathlib artifacts; no clean Lake build is claimed.
