<a name="research"></a>

# Felix Fei Research

<a name="mathematics"></a><a name="algebra-and-combinatorics"></a><a name="probability-and-stochastic-analysis"></a><a name="approximation-theory-and-pluripotential-theory"></a><a name="geometry"></a><a name="analysis-and-partial-differential-equations"></a><a name="partial-differential-equations"></a><a name="numerical-analysis"></a><a name="physics-and-quantum-information"></a><a name="quantum-information"></a><a name="statistical-mechanics"></a><a name="mathematical-physics"></a><a name="chemistry"></a>
[Mathematics](mathematics/README.md) · [Physics](physics/README.md) · [Chemistry](chemistry/README.md) &nbsp; [Index](catalog/index.md)&nbsp;·&nbsp;[Lean](catalog/formalization.md)

Research manuscripts by Felix Fei and OpenAI Astra.

<a name="featured-research"></a>

## Disproof of the one-sided Molchan–Khokhlov conjecture

For integrated fractional Brownian motion, the [2004 conjecture](https://arxiv.org/abs/math/0212281) implies that the one-sided persistence exponent satisfies $\theta_I(H)=H(1-H)$. The [strict comparison theorem](mathematics/probability/integrated-fbm-strict-persistence/README.md) gives

$$
\theta_I(H)>\theta_I(1-H),\qquad 0 \lt H \lt \tfrac{1}{2}.
$$

The strict asymmetry rules out the proposed law without assigning a value to either exponent.

[Paper](mathematics/probability/integrated-fbm-strict-persistence/integrated-fbm-strict-persistence.pdf) · [Spectral dilation in Lean](mathematics/probability/integrated-fbm-strict-persistence/lean/README.md)

## The zero-temperature Sherrington–Kirkpatrick pseudogap

For the pure zero-field model, the [terminal Parisi cavity density](physics/statistical-mechanics/sk-pankov-sharp-zero-temp-endpoint-order-linear-pseudogap/README.md) satisfies $p_1(x)\asymp |x|$ near zero. This establishes the order observed numerically by [Sommers and Dupont](https://doi.org/10.1088/0022-3719/17/32/012) and predicted by [Pankov’s scaling theory](https://arxiv.org/abs/cond-mat/0512253). The proof requires no similarity ansatz and does not determine the limiting slope.

## The Caflisch–Luke variance prediction

[Caflisch and Luke](https://doi.org/10.1063/1.865095) predicted divergent sedimentation velocity fluctuations in 1985. For periodic Stokes flow with two specified hard-core particle distributions, the [directional variance at a typical particle](physics/mathematical-physics/caflisch-luke-variance-growth/README.md) grows at least linearly in the box size in three dimensions and at least logarithmically in four.

## Exact Hausdorff measure of critical fractional Brownian ranges

For isotropic fractional Brownian motion with $N$ parameters in $\mathbb R^d$ at $Hd=N$, Talagrand proved finiteness of the range measure in 1998. The [positivity problem](https://www.cbmsweb.org/wp-content/uploads/2021/07/LectureNotesMath_1962_xiao.pdf#page=33) remained open. The [matching lower bound](mathematics/probability/critical-fbm-exact-hausdorff-gauge/README.md) yields an exact gauge at which Hausdorff measure on the range is almost surely a deterministic positive multiple of occupation measure.

[Paper](mathematics/probability/critical-fbm-exact-hausdorff-gauge/critical-fbm-hausdorff-gauge.pdf) · [Occupation identity in Lean](mathematics/probability/critical-fbm-exact-hausdorff-gauge/lean/README.md)

## Tagged-particle diffusion in low-dimensional asymmetric exclusion

[Sethuraman’s variance bounds](https://arxiv.org/abs/math/0701660) left two path limits open. In dimensions one and two, the centred ordinary tagged particle converges under diffusive scaling to Brownian motion, with convergence of the rescaled covariance. The results assume stationary Bernoulli Palm data and finite-range rates with nonzero drift and generating symmetrized support.

[One dimension with overtaking](mathematics/probability/one-dimensional-finite-range-tagged-exclusion/README.md) · [Two dimensions](mathematics/probability/axis-biased-tagged-exclusion/README.md)

## Stability of fermionic Fröhlich polarons at neutral coupling

[Frank, Lieb, Seiringer and Thomas](https://doi.org/10.1007/s10240-011-0031-5) proved stability for $U>2\alpha$ and posed the endpoint problem. At $U=2\alpha$, the [fermionic Hamiltonian](physics/mathematical-physics/fermionic-frohlich-critical-neutral-stability/README.md) without an ultraviolet cutoff admits a linear lower bound in particle number for fixed finite spin multiplicity. The ground-state energy per particle has a finite thermodynamic limit.

<a name="research-by-discipline"></a>
<a name="continuous-lifting-of-fermionic-densities"></a>
<a name="uniform-charge-gap-in-the-coulomb-lowest-landau-level"></a>
<a name="algebraic-decay-in-the-two-dimensional-xy-model"></a>

## Further results

**Analysis and geometry** &nbsp; [Lieb’s 1983 density lifting problem](mathematics/analysis/lieb-density-openness/README.md) · [Spectral geometry](mathematics/geometry/README.md#spectral-geometry)

**Quantum matter** &nbsp; [Charge gap at filling one](physics/mathematical-physics/spinful-filling-one-coulomb-charge-gap/README.md) · [Hydrogen arrays](physics/mathematical-physics/uniform-exact-london-law/README.md) · [Quantum steering](physics/quantum-information/isotropic-steering/README.md)

**Statistical mechanics** &nbsp; [Planar XY correlations](physics/statistical-mechanics/marginal-xy-algebraic-decay/README.md) · [Dipoles in an applied field](physics/statistical-mechanics/mobile-dipole-thermodynamics/README.md)
