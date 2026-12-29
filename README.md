<a name="research"></a>

# Felix Fei Research

<a name="mathematics"></a><a name="algebra-and-combinatorics"></a><a name="probability-and-stochastic-analysis"></a><a name="approximation-theory-and-pluripotential-theory"></a><a name="geometry"></a><a name="analysis-and-partial-differential-equations"></a><a name="partial-differential-equations"></a><a name="numerical-analysis"></a><a name="physics-and-quantum-information"></a><a name="quantum-information"></a><a name="statistical-mechanics"></a><a name="mathematical-physics"></a><a name="chemistry"></a>
[Mathematics](mathematics/README.md) · [Physics](physics/README.md) · [Chemistry](chemistry/README.md) &nbsp; [Index](catalog/index.md)&nbsp;·&nbsp;[Lean](catalog/formalization.md)

<a name="featured-research"></a>

## Disproof of the one-sided Molchan–Khokhlov conjecture

In a [2002 preprint](https://arxiv.org/abs/math/0212281) published in [2004](https://doi.org/10.1023/B:JOSS.0000012512.18060.a5), Molchan and Khokhlov proposed a law for integrated fractional Brownian motion that implies $\theta_I(H)=H(1-H)$. [Aurzada and Kilian](https://arxiv.org/abs/2007.01254) found the predicted asymptotics at both endpoints. We prove a [strict inequality](mathematics/probability/integrated-fbm-strict-persistence/README.md) for the one-sided persistence exponents at every pair of distinct complementary indices.

$$
\theta_I(H)>\theta_I(1-H),\qquad 0 \lt H \lt \tfrac{1}{2}.
$$

This contradicts the symmetry of the proposed formula.

[Paper](mathematics/probability/integrated-fbm-strict-persistence/integrated-fbm-strict-persistence.pdf) · [Spectral dilation in Lean](mathematics/probability/integrated-fbm-strict-persistence/lean/README.md)

<a name="the-zero-temperature-sherringtonkirkpatrick-pseudogap"></a>

## The linear pseudogap in the Sherrington–Kirkpatrick model

At zero temperature in the pure zero-field model, the [terminal Parisi cavity density](physics/statistical-mechanics/sk-pankov-sharp-zero-temp-endpoint-order-linear-pseudogap/README.md) satisfies $p_1(x)\asymp |x|$ near zero. This establishes the order observed numerically by [Sommers and Dupont in 1984](https://doi.org/10.1088/0022-3719/17/32/012) and predicted by [Pankov’s 2006 scaling theory](https://arxiv.org/abs/cond-mat/0512253). The proof requires no similarity ansatz and does not determine the limiting slope.

## The Caflisch–Luke variance prediction

[Caflisch and Luke](https://doi.org/10.1063/1.865095) predicted divergent sedimentation velocity fluctuations in 1985. We prove this divergence in periodic Stokes suspensions for sequential hard-core and Matérn type I processes under the separation hypotheses of the theorem. The [directional variance at a typical particle](physics/mathematical-physics/caflisch-luke-variance-growth/README.md) grows at least linearly in the box size in three dimensions and at least logarithmically in four.

<a name="exact-hausdorff-measure-of-critical-fractional-brownian-ranges"></a>

## Talagrand’s positivity conjecture for critical fractional Brownian ranges

For isotropic fractional Brownian motion with $N$ parameters in $\mathbb R^d$ at $Hd=N$, [Talagrand (1998)](https://doi.org/10.1007/s004400050200) proved finiteness at the gauge $r^d\log(1/r)\log\log\log(1/r)$. We settle the [positivity problem](https://www.cbmsweb.org/wp-content/uploads/2021/07/LectureNotesMath_1962_xiao.pdf#page=33) and [identify the measure](mathematics/probability/critical-fbm-exact-hausdorff-gauge/README.md). Almost surely, Hausdorff measure on the range equals a deterministic positive multiple of occupation measure.

[Paper](mathematics/probability/critical-fbm-exact-hausdorff-gauge/critical-fbm-hausdorff-gauge.pdf) · [Occupation identity in Lean](mathematics/probability/critical-fbm-exact-hausdorff-gauge/lean/README.md)

## Tagged-particle diffusion in low-dimensional asymmetric exclusion

[Sethuraman](https://arxiv.org/abs/math/0701660) established diffusive variance bounds in dimensions one and two. We prove convergence of the entire centred trajectory of the ordinary tagged particle to Brownian motion under diffusive scaling, together with convergence of the rescaled covariance. The results assume stationary Bernoulli Palm data and finite-range rates with nonzero drift and generating symmetrized support.

[One dimension with overtaking](mathematics/probability/one-dimensional-finite-range-tagged-exclusion/README.md) · [Two dimensions](mathematics/probability/axis-biased-tagged-exclusion/README.md)

## Stability of fermionic Fröhlich polarons at neutral coupling

[Frank, Lieb, Seiringer and Thomas](https://doi.org/10.1007/s10240-011-0031-5) proved stability for $U>2\alpha$ in 2011. We resolve the endpoint problem for fermions. At $U=2\alpha$, the [fermionic Hamiltonian](physics/mathematical-physics/fermionic-frohlich-critical-neutral-stability/README.md) without an ultraviolet cutoff admits a linear lower bound in particle number for fixed finite spin multiplicity. The ground-state energy per particle has a finite thermodynamic limit.

<a name="research-by-discipline"></a>

## Further results

<a name="continuous-lifting-of-fermionic-densities"></a>

**[Lieb’s 1983 openness problem](mathematics/analysis/lieb-density-openness/README.md)** · For $N\ge 2$, a jointly continuous lift prescribes the density through any normalized fermionic state in $H^1$ at fixed finite spin multiplicity.

**[Chasman’s free-plate conjecture](mathematics/analysis/chasman-free-plate-isoperimetric/README.md)** · Among smooth bounded connected domains of fixed volume, the ball uniquely maximizes the first positive eigenvalue at every positive tension and every Poisson ratio in the open admissible interval.

**[The full planar quantum-dot Faber–Krahn conjecture](physics/mathematical-physics/simply-connected-quantum-dot-faber-krahn/README.md)** · The equal-area disk uniquely minimizes the first quantum-dot Dirac eigenvalue for nonnegative masses and interior boundary angles on bounded connected planar $C^2$ domains, including domains with holes. This extends the 17 December simply connected result.

<a name="algebraic-decay-in-the-two-dimensional-xy-model"></a>

**[Algebraic decay at the inverse-fourth XY threshold](physics/statistical-mechanics/marginal-xy-algebraic-decay/README.md)** · At every positive temperature, a volume-uniform power-law upper bound strengthens the [1984 logarithmic estimate](https://www.numdam.org/article/AIHPA_1984__40_1_85_0.pdf) for the planar ferromagnet.

<a name="uniform-charge-gap-in-the-coulomb-lowest-landau-level"></a>

**[Uniform Coulomb charge gap at filling one](physics/mathematical-physics/spinful-filling-one-coulomb-charge-gap/README.md)** · In the spinful lowest Landau level on square tori at zero Zeeman energy, the gap stays positive uniformly at large flux even after minimization over all spin sectors.

[Spectral geometry](mathematics/geometry/README.md#spectral-geometry) · [London dispersion in hydrogen arrays](physics/mathematical-physics/uniform-exact-london-law/README.md) · [Equality of steering thresholds](physics/quantum-information/isotropic-steering/README.md) · [Shape dependence of dipolar free energy](physics/statistical-mechanics/mobile-dipole-thermodynamics/README.md)
