[Research](../../README.md) / [Mathematics](../README.md)

# Probability and stochastic analysis

[Random paths](#random-paths) · [Persistence](#persistence) · [Random media](#random-media) · [Interacting particles](#interacting-particles) · [Spectra](#spectra) · [Limit laws](#limit-laws)

<!-- topics -->

## Random paths

### [Exact measure of critical fractional Brownian ranges](critical-fbm-exact-hausdorff-gauge/README.md)

For an isotropic field with $N$ parameters, values in $\mathbb R^d$ and $Hd=N$, the cost of a covering set of small diameter $r$ is

$$
\phi(r)=r^d\log(1/r)\log\log\log(1/r).
$$

At this gauge, a maximal estimate for occupation densities supplies the positive lower bound missing from Talagrand’s upper estimate. The occupation identity holds simultaneously for all Borel sets. Ordinary planar Brownian motion is the classical case.

**What does the driving path determine?** The [expected signature of stopped Brownian motion](lyons-ni-stopped-brownian-signature-determinacy/README.md) fixes its signature law under an exponential moment condition. For [Brownian membranes](brownian-membranes/README.md), uniqueness of the joint law can coexist with the absence of a strong solution.

<details>
<summary>Span sets, wedges and branching Brownian motion</summary>

- [Boundary dimension and ranked gaps of Brownian span sets](brownian-span-gaps/README.md)
- [Occupation tails and conditioned paths in a wedge](brownian-wedge-occupation/README.md)
- [Angular integrability of the branching derivative martingale](branching-brownian-angular-integrability/README.md)

</details>

## Persistence

For a centred nondegenerate walk with finite variance, [survival of the integrated walk](integrated-random-walk-finite-variance/README.md) has an exact $n^{-1/4}$ asymptotic. In the [stable domain of attraction](profeta-simon-discrete-stable-persistence-and-meander/README.md) the question extends to the law of the conditioned path.

- [Strict comparison for complementary Hurst parameters](integrated-fbm-strict-persistence/README.md)
- [Noncollision of accelerating walkers and the Xu–Schwarz bound](xu-schwarz-vicious-accelerating-walkers/README.md)

## Random media

At the Hardy threshold, [uniqueness in the Mueller–Tribe moment class](mueller-tribe-second-moment-boundary/README.md) and [Gaussian fluctuations of spatial averages](hardy-critical-stochastic-heat-averages/README.md) ask different questions about the same stochastic heat equation.

<details>
<summary>Stochastic waves, trees and lattice growth</summary>

- [Superthreshold moment blowup for the stochastic wave equation](critical-stochastic-wave-moment-blowup/README.md)
- [Cover times and positive local times on compact real trees](compact-real-tree-cover-local-times/README.md)
- [Cover-time moments on conditioned Galton–Watson trees](critical-gw-cover-time-moments/README.md)
- [Spanning trees at critical disorder](makowiec-critical-disorder-spanning-tree-local-limit/README.md)
- [Cell limits and clocks on Sierpiński gaskets](chk-unscaled-gasket-cell-limit-clock/README.md)
- [Rotation-averaged lattice corrections to harmonic measure](kennedy-rotated-lattice-harmonic-measure/README.md)
- [Escape thresholds for pushing walks on the Bethe lattice](klinger-pushy-bethe/README.md)
- [Axial fluctuations in planar internal DLA](idla-planar-positive-axis/README.md)

</details>

## Interacting particles

For a tagged particle in stationary asymmetric exclusion, compare finite-range diffusion in [one dimension](one-dimensional-finite-range-tagged-exclusion/README.md) and [two dimensions](axis-biased-tagged-exclusion/README.md) with the [stable and critical limits for long jumps](one-dimensional-long-jump-tagged-exclusion/README.md).

- [Local equilibration in the one-dimensional FA-1f model](fa1f-local-equilibrium-all-densities/README.md)
- [Hydrodynamics of asymmetric maximal-entropy exclusion](asymmetric-metasep-hydrodynamics/README.md)

## Spectra

[Separated bulk energies of Wigner matrix polynomials](joint-bulk-wigner-polynomial-folding/README.md) have independent microscopic sine limits in the regular regime. For [near-critical Poisson trees](near-critical-poisson-gw-no-ac-spectrum/README.md) the question is whether an absolutely continuous spectral component exists at all.

- [Fisher–Hartwig fusion and negative powers in the spherical ensemble](spherical-fisher-hartwig-fusion-and-chaos/README.md)
- [Microscopic limits at a collapsed Ginibre wall](fully-collapsed-ginibre-wall/README.md)

## Limit laws

The [first Wasserstein coefficient in the central limit theorem](sharp-wasserstein-clt-coefficients/README.md) accounts for every lattice rank. In Zwart’s queueing problems the service tail changes the answer. A reflected Brownian limit holds for [finite service variance](zwart-symmetric-queues-heavy-traffic-problem-1/README.md), while one fixed policy [fails to have a full process limit for Pareto service times](zwart-problem-2-fixed-annular-counterexample/README.md).

---

[All papers](../../catalog/index.md) · [Lean](../../catalog/formalization.md)
