[Research](../../README.md) / [Mathematics](../README.md)

# Analysis

## [Continuous lifting of fermionic densities](lieb-density-openness/README.md)

[Lieb’s Question 2 (1983)](https://doi.org/10.1002/qua.560240302) concerns strong approximation of a prescribed state as its one-particle density varies. [Bindini and De Pascale](https://doi.org/10.1007/s00205-026-02207-2) established earlier lifting results for bosons.

For $N\ge 2$ and fixed finite spin multiplicity, the fermionic lift $T$ is jointly continuous in the strong Sobolev topologies. With $p(\Psi)=\sqrt{\rho_\Psi}$,

$$
p(T(\Psi,s))=s,\qquad T(\Psi,p(\Psi))=\Psi.
$$

The square-root density map is a Hurewicz fibration with contractible fibers. A companion paper treats [continuity of the pure and mixed ground-state functionals](../../physics/mathematical-physics/spinless-fermionic-density-lifting/README.md).

## Spectra and shape

### [Chasman’s free-plate conjecture](chasman-free-plate-isoperimetric/README.md)

[Chasman](https://arxiv.org/abs/1412.4152) formulated the full isoperimetric conjecture in 2014. The earlier nonzero-Poisson-ratio theorem assumed the angular form of the first mode. Identifying the entire first positive eigenspace on the ball removes that assumption and yields the sharp inequality for every positive tension and every interior admissible Poisson ratio.

### Spectral asymptotics and extremal domains

**[A Minkowski-measurable drum without a second Weyl coefficient](minkowski-measurable-jordan-drum-no-second-weyl-coefficient/README.md).** [Endo](https://arxiv.org/abs/2612.17027v2) exhibited distinct limiting coefficients for two Jordan drums. Here a single planar Jordan domain has two distinct subsequential limits for its normalized Dirichlet remainder.

For the [largest-Hessian operator](truncated-laplacian-circumradius-dirichlet/README.md), the circumradius formula $\pi^2/(4R^2)$ for the generalized principal eigenvalue settles the three minimization conjectures of Parini, Rossi and Salort.

**[Weyl's law for the variational Steklov spectrum of the $p$-Laplacian](nonlinear-steklov-weyl-law/README.md).** Weyl asymptotic law for genus-indexed variational p-Steklov eigenvalues on every bounded Lipschitz Euclidean domain and p>1. Provenzano’s conjecture; p=2 previously known.

## Sharp inequalities and stability

**[Iwaniec–Martin and sharp Hodge reflection norms](iwaniec-martin-all-form-sharp-norm/README.md).** [Agazzi et al.](https://arxiv.org/html/2609.28311v2#S1) established the planar theorem and announced its extension to higher-dimensional forms. A contact argument in a coclosed gauge gives the norm formula conjectured by Iwaniec and Martin in 1993.

**[The Klein–Gordon Stokes series](klein-gordon-stokes-series-pure-cubic/README.md).** The proof establishes the series representation conjectured by Gomide, Guardia, Seara and Zeng. In the pure cubic case a nonzero Stokes coefficient excludes sufficiently small single-bump breathers under the stated localization hypotheses.

<details>
<summary>Variational estimates and local stability</summary>

- [Quartic Gaussian stability at four degenerate Strichartz thresholds](schrodinger-strichartz-gaussian-all-five-thresholds/README.md)
- [Linear stability versus global minimality of the radial hedgehog](oseen-frank-radial-hedgehog/README.md)
- [Conical sheets with a free centre](conical-thin-sheets-position-only/README.md) · Independent proof of a bound also obtained by Conti and Dondl.

</details>

**[Sharp covariance directions for spectral monotonicity under Gaussian convolution](sharp-covariance-spectral-monotonicity/README.md).** Nonnegative scalar covariance directions are exactly those preserving universal log-concave Poincaré monotonicity under Gaussian convolution. Extends the scalar theorem by Klartag–Putterman.

**[The sharp local stability threshold for fractional energies of finite Blaschke products](blaschke-sharp-local-stability/README.md).** Every finite Blaschke product has a quadratic local gap for 4<p<8, quartic gap at p=8, and smooth instability above p=8. Completes the all-degree local threshold; earlier global and degree-one results cited.

## Delay equations

**[Complex balance and fixed delays](delayed-complex-balance/README.md).** For strictly positive continuous histories, every solution converges to the unique positive equilibrium in its delayed compatibility class. Each reaction may have a different finite delay on production.

## Optimal transport

**[Discontinuous Euclidean transport density for continuous data](euclidean-transport-density-continuity-counterexample/README.md).** Continuous compactly supported densities in ℝ³ can have discontinuous distance-cost transport density, including identical convex supports after adding a common density. Santambrogio’s continuity question.

---

[All papers](../../catalog/index.md) · [Lean](../../catalog/formalization.md)
