[Research](../../README.md) / [Physics and quantum information](../README.md)

# Mathematical physics

[Transport](#transport) · [Polarons](#polarons) · [Disorder](#disorder) · [Quantum matter](#quantum-matter) · [Coulomb systems](#coulomb-systems) · [Spectral geometry](#spectral-geometry)

<!-- topics -->

## Transport

### [The Caflisch–Luke prediction for sedimentation fluctuations](caflisch-luke-variance-growth/README.md)

[Caflisch and Luke (1985)](https://doi.org/10.1063/1.865095) predicted a divergence of the velocity variance in a random suspension. In the periodic Stokes model, [Duerinckx and Gloria](https://arxiv.org/abs/2004.03240) established upper bounds in 2022. For the velocity component along gravity at a typical particle, the lower bounds in a box of side $L$ are

$$
\mathrm{Var}^{0}(V_{\parallel})\ge
\begin{cases}
cL & d=3,\\
c\log L & d=4.
\end{cases}
$$

They hold for finite-time sequential hard-core placement with a fixed positive gap and for Matérn type I thinning. For the latter process the orders match. A separate theorem treats [Gloria’s scalar conductor model](https://arxiv.org/abs/1907.08182). The results concern prescribed particle distributions and leave the dynamics of screening open.

[Paper](caflisch-luke-variance-growth/proof.pdf) · [Periodic lower bounds in Lean and their inputs](caflisch-luke-variance-growth/lean-periodic-stokes-palm-rates/README.md)

### Equilibrium relaxation and memory

For the [Hairer–Mattingly chain](hairer-mattingly-equilibrium-relaxation/README.md) at equal bath temperatures, exponential relaxation in the equilibrium Gibbs $L^2$ space holds exactly for $\Gamma\ge 0$. In [Mori–Zwanzig reduction](mori-zwanzig-observed-history/README.md), persistent modes characterize uniform convergence of memory truncations for the specified finite-dimensional responses.

<details>
<summary>Fluctuations, interfaces and kinetic limits</summary>

- [The Arrhenius exponent for two-dimensional Wilson U(1)](wilson-u1-exact-arrhenius-exponent/README.md)
- [Tail rigidity for Brownian coagulation](smoluchowski-brownian-tail-rigidity/README.md)
- [Acoustic interfaces with finite flux](finite-flux-anomalous-acoustic-interfaces/README.md)
- [Steady wall-to-wall heat transport](steady-planar-wall-to-wall-optimal-heat-transport/README.md) · Alternative proof of Titov’s bound.

</details>

**[Higher-order entropy sign failures for Landau–Maxwell dynamics](higher-order-entropy-landau-maxwell/README.md).** Transfers heat-flow entropy sign failures to Landau–Maxwell dynamics, including radial fifth-order failures, third-order failures in dimension at least 41, and arbitrarily high late failures. Uses Gu–Sellke and Kitamura heat-flow counterexamples.

## Polarons

### [Stability at the neutral Fröhlich coupling](fermionic-frohlich-critical-neutral-stability/README.md)

[Frank, Lieb, Seiringer and Thomas](https://arxiv.org/pdf/1004.4892#page=3) proved stability for $U>2\alpha$ in 2011 and left the endpoint open. At $U=2\alpha$, the full fermionic Hamiltonian without an ultraviolet cutoff satisfies the form bound

$$
H_N \geq \tfrac12 T-C_q(\alpha+\alpha^2)N.
$$

The constant $C_q$ depends only on the fixed finite spin multiplicity $q$. Exact cancellation of the Coulomb pair term precedes the short-field estimates and preserves half of the electronic kinetic energy $T$ in the lower bound.

### Single-polaron dispersion

The single-polaron results establish absence of a ground state at the [Fröhlich mass-shell edge](froehlich-polaron-minimal-mass-shell-edge/README.md) and [momentum bounds for the renormalized Bose polaron](renormalized-bose-polaron-momentum-bounds/README.md).

## Disorder

### [The frequency-averaged Mott–Berezinskii coefficient](one-dimensional-anderson-averaged-mott-law/README.md)

For the Anderson model, [Klein, Lenoble and Müller](https://annals.math.princeton.edu/2007/166-2/p07) obtained an upper bound with one additional logarithmic power. At the symmetry centre of a class of one-dimensional disorder laws, the zero-temperature conductivity measure satisfies

$$
\frac{\Sigma_0((0,\nu])}{\nu}
\sim \frac{\pi n_0^2}{6\gamma_0^3}\,\nu^2\log^2(1/\nu).
$$

Here $n_0$ is the density of states and $\gamma_0$ the Lyapunov exponent. The disorder density is even, bounded, compactly supported, bounded below by a positive constant near zero and continuous except at finitely many points. [Barez](https://hexagonmath.org/2612.05872v1) independently obtained the averaged order up to constants under different hypotheses. The formula concerns frequency averages only.

### [Lifshitz tails and Poisson edge statistics](random-displacement-lifshitz-edge/README.md)

For the continuum random displacement model, full corner support yields Lifshitz bounds. Two regimes of corner probabilities admit exact tail rates and joint Poisson statistics for edge energies and localization centres.

## Quantum matter

### [Uniform charge gap in the spinful Coulomb lowest Landau level](spinful-filling-one-coulomb-charge-gap/README.md)

On a square torus of area $2\pi M$ with zero twists and zero Zeeman energy, write $E_M(n)$ for the ground energy of $n$ electrons. The charge activation energy at filling one satisfies

$$
\begin{gathered}
\Delta_M=E_M(M+1)+E_M(M-1)-2E_M(M),\\
\liminf_{M\to\infty}\Delta_M>0.
\end{gathered}
$$

The lower bound on the combined cost of adding and removing an electron holds after minimization over all spin sectors. It makes no assumption about the spin texture of a charged excitation. The [Laughlin contact-parent result](laughlin-gap-slow-positive-magnetic-fields/README.md) concerns a neutral gap for a different interaction in slowly varying positive magnetic fields.

[Paper](spinful-filling-one-coulomb-charge-gap/proof.pdf) · [Square-torus theorem in Lean](spinful-filling-one-coulomb-charge-gap/lean-entire-physical-square-LLL/README.md)

<a name="excitation-spectra-and-localization"></a>

### [Restricted spectral Landau velocity](bose-gas-zero-restricted-spectral-critical-velocity/README.md)

The restricted critical velocity vanishes in dimensions two and higher for periodic Bose gases at fixed density under the stated positive-type interaction assumptions. The thermodynamic limit precedes removal of the momentum cutoff. This refutes a positivity prediction in [Cornean, Dereziński and Ziń](https://doi.org/10.1063/1.3129489) for this spectral definition. The theorem does not address dynamical stability of flow.

### [A sharp gap bound for signed transverse-field Ising interactions](signed-tfim-spectral-width-quantum-gap/README.md)

If the interaction spectral width $w$ is smaller than the minimum transverse field $\eta$, the quantum gap is at least $2\sqrt{\eta(\eta-w)}$ for arbitrary longitudinal fields. A collective-spin sequence attains the bound asymptotically.

<details>
<summary>Dimerization, winding, localization and stacking</summary>

- [Dimerization in the spinless SSH chain](ssh-spinless-quantum-bond-peierls/README.md)
- [Extreme spatial winding in the Bose–Hubbard chain](bose-hubbard-extreme-spatial-winding/README.md)
- [Critical Wannier localization and sparse obstructions](critical-wannier-localization/README.md)
- [Stillinger’s intermediate stacking problem near the Lennard–Jones HCP–FCC transition](periodic-lennard-jones-stacking/README.md)

</details>

## Coulomb systems

### [Dispersion forces in finite hydrogen arrays](uniform-exact-london-law/README.md)

Earlier [London estimates](https://arxiv.org/abs/1308.4808v2) imposed a relation between the atom count and the minimum separation. The uniform estimate removes this restriction for hydrogen arrays. For clamped protons at positions $y_i$ with diverging minimum separation, the leading electronic energy shift is $-C_6\sum_{i<j}|y_i-y_j|^{-6}$. The relative error is uniform in the atom count and geometry in each allowed spin sector. Subtracting the exact isolated dimer energies gives the [signed Axilrod–Teller–Muto term](uniform-electronic-axilrod-teller/README.md) on the absolute error scale specified in the three-body theorem.

### Electronic density and screening

[Pointwise Scott asymptotics](pointwise-strong-scott-coulomb-core/README.md) upgrade integrated density estimates to a uniform relative error bound throughout growing nuclear cores. Macroscopic [screening in unconfined jellium](macroscopic-screening-unconfined-jellium/README.md) describes the response to weak external probes.

**[Overhauser instability in Hartree–Fock jellium](sharp-overhauser-hartree-fock-threshold/README.md).** The high-density threshold temperature has logarithmic exponent $\pi^{3/2}$. The result sharpens the [earlier temperature bound](https://arxiv.org/abs/1811.12461v2) for the unrestricted spinful Coulomb model.

<details>
<summary>Density functionals, zero-point corrections and nuclear contact</summary>

- [Pure and mixed ground-state functionals](spinless-fermionic-density-lifting/README.md) · Companion to [finite-spin density lifting](../../mathematics/analysis/lieb-density-openness/README.md).
- [A next coefficient for a radial nodal density](coulomb-zero-point-nodal-remainder-counterexample/README.md)
- [Additive corrections across radial support gaps](coulomb-radial-support-gap-correction/README.md)
- [A quantitative remainder for an explicit non-Monge family](non-monge-coulomb-quantitative-remainder/README.md)
- [Instability of nuclear contact under dispersion data](nuclear-contact-instability-coulomb-dispersion/README.md)
- [The bound branch at the critical two-electron charge](two-electron-critical-charge-bound-branch/README.md)

</details>

<details>
<summary>Nodal constraints and spin</summary>

- [The equal-radius nodal wall in lithium](coulomb-conditional-sign-lithium-fixed-node/README.md)
- [Energy cost of spin-separated signs](weak-coupling-spin-separated-fermion-signs/README.md)

</details>

## Spectral geometry

Among bounded connected planar domains of fixed area with $C^2$ boundary, the [disk uniquely minimizes](simply-connected-quantum-dot-faber-krahn/README.md) the first $\bar\partial$-Robin eigenvalue for every positive parameter, without a simple-connectivity restriction. This proves Conjectures 1.1 and 1.3 of Duran, Mas and Sanz-Perela in their full stated planar class, extending the 17 December simply connected manuscript. For $n\ge 3$ and $B\ge 2\pi n$, a unit-area annulus has a strictly smaller [magnetic Dirichlet eigenvalue](baur-magnetic-dirichlet-annulus-counterexample/README.md) of index $n$ than the disk, disproving Baur’s conjecture on bounded open sets.

- [Morse index of planar nonmagnetic vortices](planar-nonmagnetic-vortex-index/README.md) · The bound $n(n-1)$ conjectured by [del Pino, Liu, Musso, Wei and Yang](https://arxiv.org/abs/2608.04976v1) holds for every positive winding number $n$ on the whole plane.
- [A growing quadrupole mode of the Plummer sphere](om-plummer-quadrupole-linear-instability/README.md)

---

[All papers](../../catalog/index.md) · [Lean](../../catalog/formalization.md)
