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

**Many-body dispersion.** The [London law for neutral hydrogen](uniform-exact-london-law/README.md) controls the relative error uniformly over finite arrays at large minimum separation. After subtraction of the exact isolated dimer energies, the leading residual is the [signed Axilrod–Teller–Muto term](uniform-electronic-axilrod-teller/README.md). Its error is measured on an absolute scale because triangle contributions can cancel.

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

For the Coulomb lowest Landau level on square tori, the uniform lower bound on the [charge gap at filling one](spinful-filling-one-coulomb-charge-gap/README.md) allows all spin sectors at zero Zeeman field. The [Laughlin contact-parent gap](laughlin-gap-slow-positive-magnetic-fields/README.md) remains uniformly positive for a fixed smooth positive magnetic profile varying on a sufficiently slow scale in the specified sectors.

The [restricted spectral Landau velocity](bose-gas-zero-restricted-spectral-critical-velocity/README.md) vanishes in dimensions two and higher for periodic Bose gases at fixed density under the stated positive-type interaction assumptions. The thermodynamic limit precedes removal of the momentum cutoff.

<details>
<summary>Spin chains, winding, localization and stacking</summary>

- [Signed transverse-field Ising couplings and the quantum gap](signed-tfim-spectral-width-quantum-gap/README.md)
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
