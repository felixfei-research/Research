<a name="research"></a>

# Felix Fei Research

Selected results, manuscripts and companion Lean formalizations across mathematics, theoretical physics and chemistry.

[Mathematics](mathematics/README.md) · [Physics](physics/README.md) · [Chemistry](chemistry/README.md) · [Paper catalog](catalog/index.md) · [Lean formalizations](catalog/formalization.md)

<a name="featured-research"></a>

## Selected results

### Disproof of the one-sided Molchan–Khokhlov conjecture

In a [2002 preprint](https://arxiv.org/abs/math/0212281) published in [2004](https://doi.org/10.1023/B:JOSS.0000012512.18060.a5), Molchan and Khokhlov proposed a law for integrated fractional Brownian motion implying $\theta_I(H)=H(1-H)$, and [Aurzada and Kilian](https://arxiv.org/abs/2007.01254) obtained the predicted asymptotics at both endpoints. The one-sided persistence exponents satisfy a strict inequality at every pair of distinct complementary indices, contradicting the symmetry of the proposed formula.

$$
\theta_I(H)>\theta_I(1-H),\qquad 0 \lt H \lt \tfrac{1}{2}.
$$

[Overview](mathematics/probability/integrated-fbm-strict-persistence/README.md) · [Paper](mathematics/probability/integrated-fbm-strict-persistence/integrated-fbm-strict-persistence.pdf) · [Spectral dilation in Lean](mathematics/probability/integrated-fbm-strict-persistence/lean/README.md)

<a name="the-zero-temperature-sherringtonkirkpatrick-pseudogap"></a>

### Linear pseudogap in the Sherrington–Kirkpatrick model

At zero temperature in the pure zero-field Sherrington–Kirkpatrick model, the terminal Parisi cavity density satisfies $p_1(x)\asymp |x|$ near zero. This establishes the order observed numerically by [Sommers and Dupont (1984)](https://doi.org/10.1088/0022-3719/17/32/012) and predicted by [Pankov’s 2006 scaling theory](https://arxiv.org/abs/cond-mat/0512253). The proof requires no similarity ansatz and does not determine the limiting slope.

[Overview](physics/statistical-mechanics/sk-pankov-sharp-zero-temp-endpoint-order-linear-pseudogap/README.md)

### Caflisch–Luke variance prediction

[Caflisch and Luke (1985)](https://doi.org/10.1063/1.865095) predicted divergent sedimentation velocity fluctuations. In periodic Stokes suspensions for sequential hard-core and Matérn type I processes under the separation hypotheses of the theorem, the directional variance at a typical particle grows at least linearly in the box size in three dimensions and at least logarithmically in four.

[Overview](physics/mathematical-physics/caflisch-luke-variance-growth/README.md)

<a name="exact-hausdorff-measure-of-critical-fractional-brownian-ranges"></a>

### Talagrand’s positivity conjecture for critical fractional Brownian ranges

For isotropic fractional Brownian motion with $N$ parameters in $\mathbb R^d$ at $Hd=N$, [Talagrand (1998)](https://doi.org/10.1007/s004400050200) proved finiteness at the gauge $r^d\log(1/r)\log\log\log(1/r)$. The [positivity problem](https://www.cbmsweb.org/wp-content/uploads/2021/07/LectureNotesMath_1962_xiao.pdf#page=33) is settled, and almost surely the Hausdorff measure on the range equals a deterministic positive multiple of occupation measure.

[Overview](mathematics/probability/critical-fbm-exact-hausdorff-gauge/README.md) · [Paper](mathematics/probability/critical-fbm-exact-hausdorff-gauge/critical-fbm-hausdorff-gauge.pdf) · [Occupation identity in Lean](mathematics/probability/critical-fbm-exact-hausdorff-gauge/lean/README.md)

### Tagged-particle diffusion in low-dimensional asymmetric exclusion

[Sethuraman](https://arxiv.org/abs/math/0701660) established diffusive variance bounds in dimensions one and two. Under stationary Bernoulli Palm data and finite-range rates with nonzero drift and generating symmetrized support, the entire centered trajectory of the ordinary tagged particle converges under diffusive scaling to Brownian motion, together with convergence of the rescaled covariance.

[One dimension with overtaking](mathematics/probability/one-dimensional-finite-range-tagged-exclusion/README.md) · [Two dimensions](mathematics/probability/axis-biased-tagged-exclusion/README.md)

### Stability of fermionic Fröhlich polarons at neutral coupling

[Frank, Lieb, Seiringer and Thomas (2011)](https://doi.org/10.1007/s10240-011-0031-5) proved stability for $U>2\alpha$. At the neutral endpoint $U=2\alpha$, the fermionic Hamiltonian without an ultraviolet cutoff admits a linear lower bound in particle number for fixed finite spin multiplicity, and the ground-state energy per particle has a finite thermodynamic limit.

[Overview](physics/mathematical-physics/fermionic-frohlich-critical-neutral-stability/README.md)

## Further results

<a name="continuous-lifting-of-fermionic-densities"></a>
**[Lieb’s 1983 openness problem](mathematics/analysis/lieb-density-openness/README.md).** For $N\ge 2$, a jointly continuous lift prescribes the density through any normalized fermionic state in $H^1$ at fixed finite spin multiplicity.

**[Chasman’s free-plate conjecture](mathematics/analysis/chasman-free-plate-isoperimetric/README.md).** Among smooth bounded connected domains of fixed volume, the ball uniquely maximizes the first positive eigenvalue at every positive tension and every Poisson ratio in the open admissible interval.

**[Full planar quantum-dot Faber–Krahn conjecture](physics/mathematical-physics/simply-connected-quantum-dot-faber-krahn/README.md).** The equal-area disk uniquely minimizes the first quantum-dot Dirac eigenvalue for nonnegative masses and interior boundary angles on bounded connected planar $C^2$ domains, including domains with holes. This extends the 17 December simply connected result.

<a name="algebraic-decay-in-the-two-dimensional-xy-model"></a>
**[Algebraic decay at the inverse-fourth XY threshold](physics/statistical-mechanics/marginal-xy-algebraic-decay/README.md).** At every positive temperature, a volume-uniform power-law upper bound strengthens the [1984 logarithmic estimate](https://www.numdam.org/article/AIHPA_1984__40_1_85_0.pdf) for the planar ferromagnet.

<a name="uniform-charge-gap-in-the-coulomb-lowest-landau-level"></a>
**[Uniform Coulomb charge gap at filling one](physics/mathematical-physics/spinful-filling-one-coulomb-charge-gap/README.md).** In the spinful lowest Landau level on square tori at zero Zeeman energy, the gap remains uniformly positive at large flux after minimization over all spin sectors.

[Spectral geometry](mathematics/geometry/README.md#spectral-geometry) · [London dispersion in hydrogen arrays](physics/mathematical-physics/uniform-exact-london-law/README.md) · [Equality of steering thresholds](physics/quantum-information/isotropic-steering/README.md) · [Shape dependence of dipolar free energy](physics/statistical-mechanics/mobile-dipole-thermodynamics/README.md)

<a name="research-by-discipline"></a>

## Disciplines

<a name="mathematics"></a><a name="algebra-and-combinatorics"></a><a name="probability-and-stochastic-analysis"></a><a name="approximation-theory-and-pluripotential-theory"></a><a name="geometry"></a><a name="analysis-and-partial-differential-equations"></a><a name="partial-differential-equations"></a><a name="numerical-analysis"></a>
**[Mathematics](mathematics/README.md).** Persistence exponents, exact Hausdorff measures, interacting particle systems, analysis and spectral geometry.

<a name="physics-and-quantum-information"></a><a name="quantum-information"></a><a name="statistical-mechanics"></a><a name="mathematical-physics"></a>
**[Physics](physics/README.md).** Spin glasses, critical interactions, transport, quantum many-body stability and quantum information.

<a name="chemistry"></a>
**[Chemistry](chemistry/README.md).** Electronic structure, molecular energetics and variational methods in quantum chemistry.
