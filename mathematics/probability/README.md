[Research](../../README.md) / [Mathematics](../README.md)

# Probability and stochastic analysis

[Persistence](#persistence) · [Random paths](#random-paths) · [Random media](#random-media) · [Interacting particles](#interacting-particles) · [Spectra](#spectra) · [Limit laws](#limit-laws)

<!-- topics -->

## Persistence

### [The Molchan–Khokhlov conjecture for integrated fractional Brownian motion](integrated-fbm-strict-persistence/README.md)

Molchan and Khokhlov’s one-sided conjecture implies the symmetric exponent $H(1-H)$. For $I_H(t)=\int_0^t B_H(u)\,du$, the strict comparison is

$$
\theta_I(H)>\theta_I(1-H),\qquad 0 \lt H \lt \tfrac{1}{2}.
$$

The proof strengthens Molchan’s non-strict comparison by a uniform spectral dilation. More generally, the persistence exponent of fractionally integrated fractional Brownian noise is strictly decreasing in the integration order $\alpha>1-H$ at fixed $H$.

[Theorems 1 and 2](integrated-fbm-strict-persistence/integrated-fbm-strict-persistence.pdf) · [Spectral dilation in Lean](integrated-fbm-strict-persistence/lean/README.md)

### Integrated random walks

For centred nondegenerate increments of finite variance, the [survival probability of the integrated walk](integrated-random-walk-finite-variance/README.md) is asymptotic to $c n^{-1/4}$ with $c>0$ at each reachable starting point and at the origin. In the [domain of attraction of a nonmonotone strictly stable law](profeta-simon-discrete-stable-persistence-and-meander/README.md) the conditioned area–velocity process converges to the integrated stable meander under the stated hypotheses.

- [Noncollision of accelerating walkers and the Xu–Schwarz bound](xu-schwarz-vicious-accelerating-walkers/README.md)

## Random paths

### [Exact measure of critical fractional Brownian ranges](critical-fbm-exact-hausdorff-gauge/README.md)

For isotropic fractional Brownian motion with $N$ parameters, values in $\mathbb R^d$ and $Hd=N$, the exact Hausdorff gauge at small radii is

$$
\phi(r)=r^d\log(1/r)\log\log\log(1/r).
$$

A maximal estimate for occupation densities yields positivity at the gauge for which Talagrand proved finiteness. Almost surely, Hausdorff measure on the range equals a deterministic positive multiple of occupation measure simultaneously on all Borel sets. The ordinary planar Brownian case is classical.

**Determination of laws.** A positive exponential moment of the stopping time suffices for the [expected Brownian signature](lyons-ni-stopped-brownian-signature-determinacy/README.md) to determine the signature law. In the [Brownian membrane examples](brownian-membranes/README.md), uniqueness of the joint law of solution and driver holds despite the absence of a strong solution.

<details>
<summary>Span sets, wedges and branching Brownian motion</summary>

- [Boundary dimension and ranked gaps of Brownian span sets](brownian-span-gaps/README.md)
- [Occupation tails and conditioned paths in a wedge](brownian-wedge-occupation/README.md)
- [Angular integrability of the branching derivative martingale](branching-brownian-angular-integrability/README.md)

</details>

## Random media

At the Hardy threshold, [uniqueness in the Mueller–Tribe moment class](mueller-tribe-second-moment-boundary/README.md) and [Gaussian fluctuations of spatial averages](hardy-critical-stochastic-heat-averages/README.md) hold for the stochastic heat equation with inverse-square spatial noise under the respective moment and initial-data hypotheses.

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

### [Diffusion of the ordinary tagged particle in two-dimensional ASEP](axis-biased-tagged-exclusion/README.md)

For a stationary Bernoulli Palm initial law, finite-range rates with generating symmetrized support and nonzero drift yield a Brownian functional limit with positive-definite covariance. The rescaled finite-time covariance converges to the same matrix. The [revised proof](axis-biased-tagged-exclusion/proof.md) includes the unpinned term from the vertical tag shift.

The [one-dimensional finite-range theorem](one-dimensional-finite-range-tagged-exclusion/README.md) permits overtaking. For [power-law jumps with unequal tail constants](one-dimensional-long-jump-tagged-exclusion/README.md), the limit is stable for $3/2\leq\alpha<2$ and Brownian at $\alpha=2$.

- [Local equilibration in the one-dimensional FA-1f model](fa1f-local-equilibrium-all-densities/README.md)
- [Hydrodynamics of asymmetric maximal-entropy exclusion](asymmetric-metasep-hydrodynamics/README.md)

## Spectra

[Separated bulk energies of Wigner matrix polynomials](joint-bulk-wigner-polynomial-folding/README.md) have independent microscopic sine limits in the regular regime. The adjacency operator on [near-critical Poisson trees](near-critical-poisson-gw-no-ac-spectrum/README.md) has almost surely no absolutely continuous spectrum.

- [Fisher–Hartwig fusion and negative powers in the spherical ensemble](spherical-fisher-hartwig-fusion-and-chaos/README.md)
- [Microscopic limits at a collapsed Ginibre wall](fully-collapsed-ginibre-wall/README.md)

## Limit laws

**[Sharp Wasserstein coefficients in the central limit theorem](sharp-wasserstein-clt-coefficients/README.md).** For centred isotropic i.i.d. summands with a finite $(p+2)$-moment, $1<p<\infty$, the first Gaussian transport coefficient is determined at every lattice rank.

**Symmetric queues.** In Zwart’s heavy-traffic problems, a reflected Brownian limit holds under [finite service variance](zwart-symmetric-queues-heavy-traffic-problem-1/README.md). For Pareto service times of index between one and two, a fixed symmetric policy [admits no full process limit](zwart-problem-2-fixed-annular-counterexample/README.md).

---

[All papers](../../catalog/index.md) · [Lean](../../catalog/formalization.md)
