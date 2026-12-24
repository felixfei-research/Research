[Research](../../README.md) / [Physics and quantum information](../README.md)

# Mathematical physics

[Polarons](#polarons) · [Coulomb systems](#coulomb-systems) · [Quantum matter](#quantum-matter) · [Disorder](#disorder) · [Transport](#transport) · [Spectral geometry](#spectral-geometry)

<!-- topics -->

## Polarons

### [Stability at the neutral Fröhlich coupling](fermionic-frohlich-critical-neutral-stability/README.md)

At $U=2\alpha$, the full fermionic Hamiltonian without an ultraviolet cutoff satisfies the form bound

$$
H_N \geq \tfrac12 T-C_q(\alpha+\alpha^2)N.
$$

The constant $C_q$ depends only on the spin multiplicity $q$. Exact cancellation of the Coulomb pair term precedes the short-field estimates and preserves half of the electronic kinetic energy $T$ in the lower bound.

The single-polaron results establish absence of a ground state at the [Fröhlich mass-shell edge](froehlich-polaron-minimal-mass-shell-edge/README.md) and [momentum bounds for the renormalized Bose polaron](renormalized-bose-polaron-momentum-bounds/README.md).

## Coulomb systems

### [Dispersion forces in finite hydrogen arrays](uniform-exact-london-law/README.md)

For clamped protons at positions $y_i$ with diverging minimum separation, the leading electronic energy shift is $-C_6\sum_{i<j}|y_i-y_j|^{-6}$. The relative error is uniform in the atom count and geometry in each allowed spin sector. Subtracting the exact isolated dimer energies gives the [signed Axilrod–Teller–Muto term](uniform-electronic-axilrod-teller/README.md) on the absolute error scale specified in the three-body theorem.

**Electronic density and screening.** [Pointwise Scott asymptotics](pointwise-strong-scott-coulomb-core/README.md) resolve the electronic core near nuclei. Macroscopic [screening in unconfined jellium](macroscopic-screening-unconfined-jellium/README.md) describes the response to weak external probes.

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
<summary>Hartree–Fock theory and nodal constraints</summary>

- [High-density temperature exponent for Overhauser instability](sharp-overhauser-hartree-fock-threshold/README.md)
- [The equal-radius nodal wall in lithium](coulomb-conditional-sign-lithium-fixed-node/README.md)
- [Energy cost of spin-separated signs](weak-coupling-spin-separated-fermion-signs/README.md)

</details>

## Quantum matter

### [Uniform charge gap in the spinful Coulomb lowest Landau level](spinful-filling-one-coulomb-charge-gap/README.md)

On a square torus of area $2\pi M$ with zero twists and zero Zeeman energy, write $E_M(n)$ for the ground energy of $n$ electrons. The charge activation energy at filling one satisfies

$$
\begin{gathered}
\Delta_M=E_M(M+1)+E_M(M-1)-2E_M(M),\\
\liminf_{M\to\infty}\Delta_M>0.
\end{gathered}
$$

An integer-occupation estimate converts a unit change in particle number into a positive lower bound on the projected Coulomb energy. The proof permits arbitrary total spin. The [Laughlin contact-parent result](laughlin-gap-slow-positive-magnetic-fields/README.md) concerns a neutral gap for a different interaction in slowly varying positive magnetic fields.

[Paper](spinful-filling-one-coulomb-charge-gap/proof.pdf) · [Square-torus theorem in Lean](spinful-filling-one-coulomb-charge-gap/lean-entire-physical-square-LLL/README.md)

### [A sharp gap bound for signed transverse-field Ising interactions](signed-tfim-spectral-width-quantum-gap/README.md)

If the interaction spectral width $w$ is smaller than the minimum transverse field $\eta$, the quantum gap is at least $2\sqrt{\eta(\eta-w)}$ for arbitrary longitudinal fields. A collective-spin sequence attains the bound asymptotically.

### Excitation spectra and localization

The [restricted spectral Landau velocity](bose-gas-zero-restricted-spectral-critical-velocity/README.md) vanishes in dimensions two and higher for periodic Bose gases at fixed density under the stated positive-type interaction assumptions. The thermodynamic limit precedes removal of the momentum cutoff.

<details>
<summary>Dimerization, winding, localization and stacking</summary>

- [Dimerization in the spinless SSH chain](ssh-spinless-quantum-bond-peierls/README.md)
- [Extreme spatial winding in the Bose–Hubbard chain](bose-hubbard-extreme-spatial-winding/README.md)
- [Critical Wannier localization and sparse obstructions](critical-wannier-localization/README.md)
- [Periodic stacks near the Lennard–Jones HCP–FCC transition](periodic-lennard-jones-stacking/README.md)

</details>

## Disorder

For a class of one-dimensional Anderson models, the [Mott–Berezinskii calculation](one-dimensional-anderson-averaged-mott-law/README.md) identifies the coefficient of the **frequency-averaged** conductivity. The sharp order overlaps Barez’s concurrent work. For the [continuum random displacement model](random-displacement-lifshitz-edge/README.md), full corner support yields Lifshitz bounds. Two regimes of corner probabilities admit exact tail rates and joint Poisson statistics for edge energies and localization centres.

## Transport

For the [Hairer–Mattingly chain](hairer-mattingly-equilibrium-relaxation/README.md) with equal bath temperatures, exponential relaxation in the equilibrium Gibbs $L^2$ space holds exactly for $\Gamma\ge 0$. In [Mori–Zwanzig reduction](mori-zwanzig-observed-history/README.md), persistent modes characterize uniform convergence of memory truncations for the specified finite-dimensional responses.

<details>
<summary>Fluctuations, interfaces and kinetic limits</summary>

- [The Arrhenius exponent for two-dimensional Wilson U(1)](wilson-u1-exact-arrhenius-exponent/README.md)
- [Caflisch–Luke variance growth in conductor and Stokes models](caflisch-luke-variance-growth/README.md)
- [Acoustic interfaces with finite flux](finite-flux-anomalous-acoustic-interfaces/README.md)
- [Tail rigidity for Brownian coagulation](smoluchowski-brownian-tail-rigidity/README.md)
- [Steady wall-to-wall heat transport](steady-planar-wall-to-wall-optimal-heat-transport/README.md) · Alternative proof of Titov’s bound.

</details>

## Spectral geometry

Among bounded simply connected planar domains of fixed area with $C^2$ boundary, the [disk uniquely minimizes](simply-connected-quantum-dot-faber-krahn/README.md) the first $\bar\partial$-Robin eigenvalue for every positive parameter. For $n\ge 3$ and $B\ge 2\pi n$, a unit-area annulus has a strictly smaller [magnetic Dirichlet eigenvalue](baur-magnetic-dirichlet-annulus-counterexample/README.md) of index $n$ than the disk.

- [Morse index of planar nonmagnetic vortices](planar-nonmagnetic-vortex-index/README.md)
- [A growing quadrupole mode of the Plummer sphere](om-plummer-quadrupole-linear-instability/README.md)

---

[All papers](../../catalog/index.md) · [Lean](../../catalog/formalization.md)
