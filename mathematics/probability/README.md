[Research](../../README.md) / [Mathematics](../README.md)

# Probability and stochastic analysis

[Persistence](#persistence) · [Random paths](#random-paths) · [Interacting particles](#interacting-particles) · [Random media](#random-media) · [Spectra](#spectra) · [Limit laws](#limit-laws) · [Conditioned Brownian motion](#conditioned-brownian-motion) · [Random stable roommates](#random-stable-roommates)

<!-- topics -->

## Persistence

### [The Molchan–Khokhlov conjecture for integrated fractional Brownian motion](integrated-fbm-strict-persistence/README.md)

The one-sided conjecture of Molchan and Khokhlov, [first circulated in 2002](https://arxiv.org/abs/math/0212281) and [published in 2004](https://doi.org/10.1023/B:JOSS.0000012512.18060.a5), implies the symmetric exponent $H(1-H)$. For $I_H(t)=\int_0^t B_H(u)\,du$, the strict comparison is

$$
\theta_I(H)>\theta_I(1-H),\qquad 0 \lt H \lt \tfrac{1}{2}.
$$

[Aurzada and Kilian](https://arxiv.org/abs/2007.01254) obtained endpoint asymptotics consistent with the conjecture. A uniform spectral dilation strengthens [Molchan’s non-strict comparison](https://arxiv.org/abs/2509.10265v12) to a strict inequality throughout the interval. More generally, the persistence exponent of fractionally integrated fractional Brownian noise is strictly decreasing in the integration order $\alpha>1-H$ at fixed $H$.

[Theorems 1 and 2](integrated-fbm-strict-persistence/integrated-fbm-strict-persistence.pdf) · [Spectral dilation in Lean](integrated-fbm-strict-persistence/lean/README.md)

### Integrated random walks

[Denisov and Wachtel](https://arxiv.org/abs/1207.2270) obtained the exit-time asymptotic under a moment assumption above order two. For centred nondegenerate i.i.d. increments of finite variance alone, the [survival probability of the integrated walk](integrated-random-walk-finite-variance/README.md) is asymptotic to $c n^{-1/4}$ with $c>0$ at each reachable starting point and at the origin. In the [domain of attraction of a nonmonotone strictly stable law](profeta-simon-discrete-stable-persistence-and-meander/README.md) the conditioned area–velocity process converges to the integrated stable meander under the stated hypotheses.

For [accelerating Brownian walkers](xu-schwarz-vicious-accelerating-walkers/README.md), the persistence exponent is strictly below the Xu–Schwarz pair-count bound for all $N\ge3$.

**[Scaling Laws for the First-Passage Exponents of Brownian Ranks](brownian-rank-scaling/README.md).** Brownian central-rank persistence has a Gaussian-process exponent with a strict circular-cone gap; initially leading tagged bulk rank has the exact cone curve. Ben-Naim–Krapivsky predictions.

**[The Scaling Limit of Brownian Inversion Persistence](brownian-inversion-persistence/README.md).** Brownian inversion-count central-window exponents converge to a Gaussian persistence exponent strictly above the circular-cone prediction.

## Random paths

### [Exact measure of critical fractional Brownian ranges](critical-fbm-exact-hausdorff-gauge/README.md)

For isotropic fractional Brownian motion with $N$ parameters, values in $\mathbb R^d$ and $Hd=N$, the exact Hausdorff gauge at small radii is

$$
\phi(r)=r^d\log(1/r)\log\log\log(1/r).
$$

A maximal estimate for occupation densities yields positivity at the gauge for which [Talagrand proved finiteness in 1998](https://doi.org/10.1007/s004400050200). Almost surely, Hausdorff measure on the range equals a deterministic positive multiple of occupation measure simultaneously on all Borel sets. The ordinary planar Brownian case is classical.

### [Determinacy of stopped Brownian signatures](lyons-ni-stopped-brownian-signature-determinacy/README.md)

[Lyons and Ni](https://arxiv.org/abs/1101.5902) posed the determinacy problem for Brownian motion stopped on leaving a bounded domain in 2011. For any stopping time with a positive exponential moment, the expected signature determines the signature law among all Borel probability measures on the entire group-like tensor space. The result removes the analytic conditions on competing laws in [Liu, Lyu and Ni, Corollary 3.28](https://arxiv.org/abs/2609.06980).

### Pathwise uniqueness and random sets

**[Brownian membranes](brownian-membranes/README.md).** The flat and circular examples answer Atar and Budhiraja’s Problems 1a and 1b. Joint uniqueness in law holds despite the absence of a strong solution.

<details>
<summary>Span sets, wedges and branching Brownian motion</summary>

- [Boundary dimension and ranked gaps of Brownian span sets](brownian-span-gaps/README.md)
- [Occupation tails and conditioned paths in a wedge](brownian-wedge-occupation/README.md)
- [Angular integrability of the branching derivative martingale](branching-brownian-angular-integrability/README.md)

</details>

**[Chronological reconstruction of Brownian paths from occupation measures: a dimension dichotomy](brownian-chronological-reconstruction/README.md).** Conditional path laws at fixed times and for bridges are nonatomic in dimensions 1–3; fixed nonzero Lévy-area functionals are also nonatomic in dimensions 2–3. High-dimensional recovery is due to Pemantle–Peres–Pitman–Yor.

**[Failure of Stability of ρ-Irregularity under Smooth Additive Perturbations](failure-of-rho-irregularity-under-smooth-additive-perturbations/README.md).** A continuous Hölder path can be (γ,ρ)-irregular yet lose that same spatial irregularity exponent under addition of the function t. Galeati–Gubinelli’s smooth-perturbation question.

**[Explicit spectral laws for Brownian occupation times of orthants and planar sectors](brownian-orthant-sector-law/README.md).** Explicit convergent finite-matrix laws and quantitative approximation for Brownian occupation times of all orthants and planar sectors.

## Interacting particles

<a name="diffusion-of-the-ordinary-tagged-particle-in-two-dimensional-asep"></a>

### Tagged-particle diffusion in low dimensions

[Sethuraman (2006)](https://arxiv.org/abs/math/0701660) obtained diffusive-order variance bounds for two low-dimensional cases of finite-range asymmetric exclusion with drift. The path limits remained open. Under stationary Bernoulli Palm initial data and generating symmetrized support, the centred ordinary tagged particle has a Brownian functional limit and its rescaled covariance converges.

**[Two dimensions](axis-biased-tagged-exclusion/README.md).** The limiting covariance is positive definite. The [corrected proof](axis-biased-tagged-exclusion/proof.md) controls the unpinned term in the vertical tag shift.

**[One dimension](one-dimensional-finite-range-tagged-exclusion/README.md).** Non-nearest-neighbour jumps permit overtaking. The argument controls the rank of the tagged particle as well as the particle current.

For [power-law jumps with unequal tail constants in one dimension](one-dimensional-long-jump-tagged-exclusion/README.md), the limit is stable for $3/2\leq\alpha\lt 2$ and Brownian at $\alpha=2$.

### Local equilibrium and hydrodynamics

The [one-dimensional FA-1f theorem](fa1f-local-equilibrium-all-densities/README.md) resolves [Martinelli, Shapira and Toninelli’s two conjectures](https://arxiv.org/pdf/2510.20461#page=2) at every vacancy density in $(0,1)$. Exponential convergence follows from an exponential tail on the distance to the nearest initial vacancy.

For [asymmetric maximal-entropy exclusion](asymmetric-metasep-hydrodynamics/README.md) on the ring, a second Fourier mode distinguishes totally asymmetric dynamics from the symmetric evolution even after translation and time rescaling. This gives a counterexample to the proposed reduction in [Offret’s 2026 work](https://arxiv.org/abs/2603.03910).

**[Sharp uniform-in-time propagation of chaos on symmetric weighted networks](sharp-uniform-time-chaos-symmetric-weighted-networks/README.md).** Sharp uniform-in-time averaged marginal relative-entropy propagation of chaos on arbitrary symmetric weighted networks under strong confinement. Extends He’s homogeneous model comparison.

## Random media

**[The Mueller–Tribe moment problem](mueller-tribe-second-moment-boundary/README.md).** For the stochastic heat equation with inverse-square spatial covariance, uniqueness in law extends to the initial-energy boundary, including the Hardy coupling. Above that threshold there is no nonnegative solution in the stated local second-moment class.

**[Gaussian fluctuations at criticality](hardy-critical-stochastic-heat-averages/README.md).** A quantitative central limit theorem for spatial averages at the Hardy coupling resolves the problem in [Kuzgun and Tao’s Remark 1.3](https://arxiv.org/abs/2411.09058v2).

**[Moment blowup for the stochastic wave equation](critical-stochastic-wave-moment-blowup/README.md).** In three dimensions with static spatial white noise, the truncated Wick chaos diverges in $L^p$ above the time conjectured by Balan, Le Chen and Xia Chen for every real $p>2$.

<details>
<summary>Trees, lattice walks and growth</summary>

- [Cover times and positive local times on compact real trees](compact-real-tree-cover-local-times/README.md)
- [Cover-time moments on conditioned Galton–Watson trees](critical-gw-cover-time-moments/README.md)
- [Spanning trees at critical disorder](makowiec-critical-disorder-spanning-tree-local-limit/README.md)
- [Cell limits and clocks on Sierpiński gaskets](chk-unscaled-gasket-cell-limit-clock/README.md)
- [Rotation-averaged lattice corrections to harmonic measure](kennedy-rotated-lattice-harmonic-measure/README.md)
- [Escape thresholds for pushing walks on the Bethe lattice](klinger-pushy-bethe/README.md)
- [Axial fluctuations in planar internal DLA](idla-planar-positive-axis/README.md)

</details>

## Spectra

[Separated bulk energies of Wigner matrix polynomials](joint-bulk-wigner-polynomial-folding/README.md) have independent microscopic sine limits in the regular regime. The adjacency operator on [near-critical Poisson trees](near-critical-poisson-gw-no-ac-spectrum/README.md) has almost surely no absolutely continuous spectrum.

- [Fisher–Hartwig fusion and negative powers in the spherical ensemble](spherical-fisher-hartwig-fusion-and-chaos/README.md)
- [Microscopic limits at a collapsed Ginibre wall](fully-collapsed-ginibre-wall/README.md)

## Limit laws

**[Sharp Wasserstein coefficients in the central limit theorem](sharp-wasserstein-clt-coefficients/README.md).** For centred isotropic i.i.d. summands with a finite $(p+2)$-moment, $1<p<\infty$, the first Gaussian transport coefficient is determined at every lattice rank.

### Zwart’s heavy-traffic problems for symmetric queues

[Zwart (2022)](https://arxiv.org/html/2202.02366v1#S2) asked whether queue-length processes converge across symmetric positional disciplines. The answer for an initially empty queue depends on the service-time distribution.

**[Problem 1. Finite variance](zwart-symmetric-queues-heavy-traffic-problem-1/README.md).** Every symmetric positional discipline gives a reflected Brownian limit.

**[Problem 2. Infinite variance](zwart-problem-2-fixed-annular-counterexample/README.md).** For each Pareto index between one and two in the strictly subcritical regime, a fixed symmetric policy has no full process limit, despite discipline-independent fixed-time laws.

**[Joint logarithmic dilation inequalities for symmetric stable and tempered stable sums](logarithmic-brunn-minkowski-stable-random-sums-companion/README.md).** Joint logarithmic dilation inequalities for sums of independent symmetric stable and tempered stable random vectors.

## Conditioned Brownian motion

**[Boundary maxima](conditioned-brownian-lifetime/README.md).** In a smooth bounded simply connected planar domain, the expected lifetime strictly increases as either interior endpoint moves away from the other along their hyperbolic geodesic.

## Random stable roommates

**[Density independence](stable-roommates-density/README.md).** For even n and np/(log n)² tending to infinity, the solvability probabilities on G(n,p) and the complete graph differ by less than any fixed inverse power of n asymptotically.

**[Fixed mean degree](stable-roommates-sparse/README.md).** For every fixed c > 0, the solvability probability on G(n,c/n) has an explicit limit through both parities.

**[Odd-cycle mass](stable-roommates-odd-cycle-mass/README.md).** The number of vertices on nontrivial odd cycles of a random stable partition, divided by √n, converges in law and in every positive moment to a product of independent arcsine and Rayleigh variables.

**[Sharp asymptotics for odd random stable roommates with varying acceptability density](stable-roommates-odd-solvability/README.md).** For odd n and npₙ/log² n→∞, the stable matching probability is asymptotic to an explicit positive factor times n³⁄⁴ exp(−√(npₙ)). Replaces Glitzner–Manlove’s odd-population prediction.

## Random colorings

**[A bijection between the Holroyd–Liggett coloring laws and nonuniqueness of the four-coloring](holroyd-liggett-four-color-nonuniqueness/README.md).** Stationary one-dependent proper four-color laws on the integers correspond bijectively to stationary two-dependent proper three-color laws. Four-color nonuniqueness uses Li’s three-color nonuniqueness.

## Stochastic equations

**[Pathwise uniqueness for strictly inward square-root diffusions without ellipticity](strict-inward-square-root-diffusions/README.md).** Strictly inward square-root diffusions on smooth bounded domains have pathwise uniqueness even with singular or vanishing normal noise. Extends He’s varying-normal and nonzero-normal comparisons.

**[The sharp drift regularity threshold for tangential square-root diffusions](tangential-square-root-threshold/README.md).** For tangential square-root boundary noise and weak inwardness, C¹,¹ drift regularity suffices; C¹,α counterexamples exist for every α<1.

**[Pathwise uniqueness for catalytic branching diffusions with coupled square-root rates](catalytic-branching-coupled-square-root-rates/README.md).** Pathwise uniqueness for finite catalytic branching networks with root-Lipschitz rates, strict inwardness on interacting faces and shared or degenerate noise. Extends the prior cyclic ratio-based comparisons.

---

[All papers](../../catalog/index.md) · [Lean](../../catalog/formalization.md)
