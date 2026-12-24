[Research](../../README.md) / [Physics and quantum information](../README.md)

# Statistical mechanics

## [Algebraic correlation decay in the marginal two-dimensional XY model](marginal-xy-algebraic-decay/README.md)

On finite subsets of the square lattice with free boundary or on square tori, assume $0\le K_{uv}\le B(1+d(u,v))^{-4}$ for the temperature-scaled couplings. For every finite $B$, there are constants $C_B<\infty$ and $\delta_B>0$ independent of the volume and couplings such that

$$
0\le \langle\cos(\theta_x-\theta_y)\rangle
\le C_B(1+d(x,y))^{-\delta_B}.
$$

The estimate strengthens the logarithmic bound of Messager, Miracle-Solé and Ruiz. It excludes the asymptotic $C(r)\sim c(\log r)^{-\eta}$ with $c,\eta>0$ in free or periodic thermodynamic limits. The optimal exponent remains undetermined.

[Paper](marginal-xy-algebraic-decay/proof.pdf) · [Finite-volume Gibbs bound in Lean](marginal-xy-algebraic-decay/lean-gibbs-decay/README.md)

## [The zero-temperature Sherrington–Kirkpatrick pseudogap](sk-pankov-sharp-zero-temp-endpoint-order-linear-pseudogap/README.md)

In the pure zero-field model, the cavity density satisfies the two-sided estimate $p_t(x)\asymp \sqrt{1-t}+|x|$ uniformly near $(1,0)$. The terminal law has a continuous density of linear order near zero. The proof combines moment identities for the Parisi minimizer, parabolic barriers and an inverse-flow representation of the density.

## Order and correlations

The [repulsive nearest-neighbour Bose–Hubbard chain](bose-hubbard-chain-all-temperatures/README.md) exhibits exponential clustering at every positive temperature. For one-dimensional Gaussian Ising interactions with decay exponent $1<\alpha<2$, [quenched coexistence on the Nishimori line](long-range-gaussian-nishimori-coexistence/README.md) holds at low temperature.

The [thermodynamics of mobile dipoles](mobile-dipole-thermodynamics/README.md) separates the local bulk free energy from a nonlocal shape-dependent term.

## Relaxation and inference

- [Cubic gap asymptotics for the zero-field Rubinstein–Duke chain](rubinstein-duke-zero-field-renewal-gap/README.md)
- [Increasing relative entropy in a cooling granular gas](granular-hcs-relative-entropy/README.md)
- [Divergence of exact finite-range Gibbs fits](exact-gibbs-fit-divergence/README.md)

---

[All papers](../../catalog/index.md) · [Lean](../../catalog/formalization.md)
