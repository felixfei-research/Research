[Research](../../README.md) / [Physics and quantum information](../README.md)

# Statistical mechanics

## [The zero-temperature Sherrington–Kirkpatrick pseudogap](sk-pankov-sharp-zero-temp-endpoint-order-linear-pseudogap/README.md)

[Sommers and Dupont (1984)](https://doi.org/10.1088/0022-3719/17/32/012) studied the distribution of frozen fields numerically. [Pankov (2006)](https://arxiv.org/abs/cond-mat/0512253) obtained linear suppression from a scaling ansatz. For the pure zero-field model, the density of the Parisi cavity diffusion satisfies

$$
p_t(x)\asymp \sqrt{1-t}+|x|
$$

uniformly near $(1,0)$. The proof gives two-sided estimates for the actual minimizer. The terminal density is continuous and $p_1(x)\asymp |x|$ near zero. The estimates do not identify a limiting slope.

[Paper](sk-pankov-sharp-zero-temp-endpoint-order-linear-pseudogap/sk-pankov-sharp-zero-temp-endpoint-order-linear-pseudogap.pdf) · [Lean deductions and hypotheses](sk-pankov-sharp-zero-temp-endpoint-order-linear-pseudogap/lean/README.md)

## [Shape-dependent thermodynamics of dipoles in an applied field](mobile-dipole-thermodynamics/README.md)

At zero field, the [thermodynamic limit for dipolar media](https://arxiv.org/abs/cond-mat/0012280) is independent of sample shape. In a field, [Lebowitz’s problem](https://arxiv.org/pdf/2202.01760#page=7) concerns the dependence of free energy on the shape of a macroscopic sample.

For mobile hard-core dipoles in three dimensions, a variational principle couples particle density and polarization through a local convex cost and a nonlocal longitudinal projection. It applies at positive temperature below close packing in the stated classical and quantum models. [Jiang et al.](https://arxiv.org/abs/2612.10503) established the ellipsoid law for fixed classical lattice spins.

## [Algebraic correlation decay in the marginal two-dimensional XY model](marginal-xy-algebraic-decay/README.md)

On finite subsets of the square lattice with free boundary or on square tori, assume $0\le K_{uv}\le B(1+d(u,v))^{-4}$ for the temperature-scaled couplings. For every finite $B$, there are constants $C_B<\infty$ and $\delta_B>0$ independent of the volume and couplings such that

$$
0\le \langle\cos(\theta_x-\theta_y)\rangle
\le C_B(1+d(x,y))^{-\delta_B}.
$$

The estimate strengthens the logarithmic bound of Messager, Miracle-Solé and Ruiz. It excludes the [proposed asymptotic](https://arxiv.org/abs/2609.39267v2) $C(r)\sim c(\log r)^{-\eta}$ with $c,\eta>0$ in free or periodic thermodynamic limits. The optimal exponent remains undetermined.

[Paper](marginal-xy-algebraic-decay/proof.pdf) · [Finite-volume Gibbs bound in Lean](marginal-xy-algebraic-decay/lean-gibbs-decay/README.md)

## Relaxation and inference

**[Reptation and the Rubinstein–Duke renewal time](rubinstein-duke-zero-field-renewal-gap/README.md).** The cubic dependence on chain length was predicted by reptation theory and studied [numerically](https://arxiv.org/abs/cond-mat/0201583). For the full signed generator at zero field, the exact limit is $\tau(N)/N^3\to 2d/\pi^2$ in the time convention of the paper.

**[Relative entropy in a freely cooling granular gas](granular-hcs-relative-entropy/README.md).** For the homogeneous inelastic hard-sphere Boltzmann equation, entropy relative to the cooling profile can increase at every restitution coefficient strictly between zero and one.

**[Divergence of exact Gibbs fits](exact-gibbs-fit-divergence/README.md).** A counterexample to van Enter, Fernández and Sokal’s Conjecture 5.1(i) uses a chosen nested family of finite-range spaces. The conventional full-range cutoff is a separate case.

## Order and correlations

The [repulsive nearest-neighbour Bose–Hubbard chain](bose-hubbard-chain-all-temperatures/README.md) exhibits exponential clustering at every positive temperature. For one-dimensional Gaussian Ising interactions with decay exponent $1<\alpha<2$, [quenched coexistence on the Nishimori line](long-range-gaussian-nishimori-coexistence/README.md) holds at low temperature.

---

[All papers](../../catalog/index.md) · [Lean](../../catalog/formalization.md)
