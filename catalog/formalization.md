[Research](../README.md) / [All papers](index.md)

<a name="formalization-materials"></a>

# Lean proofs

## [Hausdorff measure and the occupation identity](../mathematics/probability/critical-fbm-exact-hausdorff-gauge/lean/README.md)

For critical fractional Brownian motion the [main declaration](../mathematics/probability/critical-fbm-exact-hausdorff-gauge/lean/CriticalRange/LiteralCriticalManuscriptFull.lean) takes a realization of the specified Gaussian law and proves the occupation identity simultaneously for all Borel sets. The [audit](../mathematics/probability/critical-fbm-exact-hausdorff-gauge/lean/AuditMainManuscript.lean) lists the declarations to check.

## Theorem statements and hypotheses

**Theorem statements.** The [Coulomb counterexample](../chemistry/hartree-fock-kinetic-energy/lean/README.md) separates the [definitions](../chemistry/hartree-fock-kinetic-energy/lean/StatementAudit.lean) from the [existence theorem](../chemistry/hartree-fock-kinetic-energy/lean/Research/HFFullCounterexample.lean). The [quantum Pascal proof](../mathematics/quantum-pascal-conjecture/lean/README.md) includes the correspondence with the original character order.

**External inputs.** The [symplectic rigidity proof](../mathematics/geometry/symplectic-polar-ehz-capacity-equality/lean-planar-santalo-reduction/README.md) takes six facts about capacity as inputs. The [Fröhlich calculation](../physics/mathematical-physics/fermionic-frohlich-critical-neutral-stability/lean/README.md) checks cancellation in one identity. The energy estimates needed for stability are in the paper.

## Proofs by subject

Each entry leads to the relevant part of a project. Package pages give the precise scope, toolchain and replay instructions.

<!-- inventory -->

## Mathematics

### Algebra and combinatorics

- <a name="mathematics--quantum-pascal-conjecture"></a>[Proof of the quantum Pascal conjecture](../mathematics/quantum-pascal-conjecture/README.md#lean)

### Probability and stochastic analysis

<details>
<summary>Random paths (6)</summary>

- <a name="mathematics--probability--brownian-membranes"></a>[Atar–Budhiraja problems 1a and 1b: Brownian membranes without strong solutions](../mathematics/probability/brownian-membranes/README.md#lean)
- <a name="mathematics--probability--brownian-span-gaps"></a>[Brownian span set: boundary dimension 1/2 and ranked-gap exponent −2](../mathematics/probability/brownian-span-gaps/README.md#lean)
- <a name="mathematics--probability--critical-fbm-exact-hausdorff-gauge"></a>[Exact Hausdorff measure of critical fractional Brownian ranges](../mathematics/probability/critical-fbm-exact-hausdorff-gauge/README.md#lean)
- <a name="mathematics--probability--brownian-wedge-occupation"></a>[Exact tail constants and conditioned paths for Brownian wedge occupation](../mathematics/probability/brownian-wedge-occupation/README.md#lean)
- <a name="mathematics--probability--lyons-ni-stopped-brownian-signature-determinacy"></a>[Expected signatures determine stopped Brownian signature laws](../mathematics/probability/lyons-ni-stopped-brownian-signature-determinacy/README.md#lean)
- <a name="mathematics--probability--branching-brownian-angular-integrability"></a>[Sharp angular integrability for the derivative martingale of branching Brownian motion](../mathematics/probability/branching-brownian-angular-integrability/README.md#lean)

</details>

<details>
<summary>Persistence (4)</summary>

- <a name="mathematics--probability--integrated-random-walk-finite-variance"></a>[Exact n⁻¹⁄⁴ persistence of integrated random walks under finite variance](../mathematics/probability/integrated-random-walk-finite-variance/README.md#lean)
- <a name="mathematics--probability--profeta-simon-discrete-stable-persistence-and-meander"></a>[Profeta–Simon persistence exponent and meander for integrated random walks](../mathematics/probability/profeta-simon-discrete-stable-persistence-and-meander/README.md#lean)
- <a name="mathematics--probability--xu-schwarz-vicious-accelerating-walkers"></a>[Proof of the Xu–Schwarz persistence bound for vicious accelerating walkers](../mathematics/probability/xu-schwarz-vicious-accelerating-walkers/README.md#lean)
- <a name="mathematics--probability--integrated-fbm-strict-persistence"></a>[Strict persistence asymmetry of integrated fractional Brownian motion](../mathematics/probability/integrated-fbm-strict-persistence/README.md#lean)

</details>

<details>
<summary>Random media (10)</summary>

- <a name="mathematics--probability--critical-gw-cover-time-moments"></a>[Convergence of cover-time moments for critical Galton–Watson trees](../mathematics/probability/critical-gw-cover-time-moments/README.md#lean)
- <a name="mathematics--probability--hardy-critical-stochastic-heat-averages"></a>[Critical spatial averages of the stochastic heat equation at the Hardy threshold](../mathematics/probability/hardy-critical-stochastic-heat-averages/README.md#lean)
- <a name="mathematics--probability--compact-real-tree-cover-local-times"></a>[Equivalence of cover time and positive local times on compact real trees](../mathematics/probability/compact-real-tree-cover-local-times/README.md#lean)
- <a name="mathematics--probability--klinger-pushy-bethe"></a>[Exact escape and finite-range laws for pushing walks on the Bethe lattice](../mathematics/probability/klinger-pushy-bethe/README.md#lean)
- <a name="mathematics--probability--idla-planar-positive-axis"></a>[Joint Gaussian fluctuations on the positive axis of planar internal DLA](../mathematics/probability/idla-planar-positive-axis/README.md#lean)
- <a name="mathematics--probability--kennedy-rotated-lattice-harmonic-measure"></a>[Kennedy’s first-order harmonic measure formula for rotated lattice walks](../mathematics/probability/kennedy-rotated-lattice-harmonic-measure/README.md#lean)
- <a name="mathematics--probability--makowiec-critical-disorder-spanning-tree-local-limit"></a>[Local limit of random spanning trees at critical disorder](../mathematics/probability/makowiec-critical-disorder-spanning-tree-local-limit/README.md#lean)
- <a name="mathematics--probability--mueller-tribe-second-moment-boundary"></a>[Mueller–Tribe uniqueness at the Hardy boundary and nonexistence beyond it](../mathematics/probability/mueller-tribe-second-moment-boundary/README.md#lean)
- <a name="mathematics--probability--critical-stochastic-wave-moment-blowup"></a>[Sharp superthreshold moment blowup for the 3D stochastic wave equation](../mathematics/probability/critical-stochastic-wave-moment-blowup/README.md#lean)
- <a name="mathematics--probability--chk-unscaled-gasket-cell-limit-clock"></a>[Sierpiński gaskets: unscaled cell limits and exact clock constants](../mathematics/probability/chk-unscaled-gasket-cell-limit-clock/README.md#lean)

</details>

<details>
<summary>Interacting particles (5)</summary>

- <a name="mathematics--probability--one-dimensional-finite-range-tagged-exclusion"></a>[Diffusive limit of an ordinary tagged particle in one-dimensional finite-range asymmetric exclusion](../mathematics/probability/one-dimensional-finite-range-tagged-exclusion/README.md#lean)
- <a name="mathematics--probability--axis-biased-tagged-exclusion"></a>[Diffusive limit of the ordinary tagged particle in 2D finite-range asymmetric exclusion](../mathematics/probability/axis-biased-tagged-exclusion/README.md#lean)
- <a name="mathematics--probability--asymmetric-metasep-hydrodynamics"></a>[Finite-density hydrodynamics of asymmetric maximal-entropy exclusion](../mathematics/probability/asymmetric-metasep-hydrodynamics/README.md#lean)
- <a name="mathematics--probability--fa1f-local-equilibrium-all-densities"></a>[Proof of Martinelli–Shapira–Toninelli conjectures 1 and 2 for the 1D FA-1f model](../mathematics/probability/fa1f-local-equilibrium-all-densities/README.md#lean)
- <a name="mathematics--probability--one-dimensional-long-jump-tagged-exclusion"></a>[Tagged-particle invariance principles for 1D long-range asymmetric exclusion](../mathematics/probability/one-dimensional-long-jump-tagged-exclusion/README.md#lean)

</details>

<details>
<summary>Spectra (4)</summary>

- <a name="mathematics--probability--spherical-fisher-hartwig-fusion-and-chaos"></a>[Fixed-shape Fisher–Hartwig fusion and negative-power Gaussian chaos in the spherical ensemble](../mathematics/probability/spherical-fisher-hartwig-fusion-and-chaos/README.md#lean)
- <a name="mathematics--probability--fully-collapsed-ginibre-wall"></a>[Free energy and microscopic limits at a collapsed Ginibre wall](../mathematics/probability/fully-collapsed-ginibre-wall/README.md#lean)
- <a name="mathematics--probability--near-critical-poisson-gw-no-ac-spectrum"></a>[No quenched absolutely continuous spectrum on near-critical Poisson Galton–Watson trees](../mathematics/probability/near-critical-poisson-gw-no-ac-spectrum/README.md#lean)
- <a name="mathematics--probability--joint-bulk-wigner-polynomial-folding"></a>[Wigner matrix polynomials: joint bulk sine limits and spectral folding](../mathematics/probability/joint-bulk-wigner-polynomial-folding/README.md#lean)

</details>

<details>
<summary>Limit laws (3)</summary>

- <a name="mathematics--probability--sharp-wasserstein-clt-coefficients"></a>[Sharp Wasserstein CLT coefficients for all lattice ranks](../mathematics/probability/sharp-wasserstein-clt-coefficients/README.md#lean)
- <a name="mathematics--probability--zwart-symmetric-queues-heavy-traffic-problem-1"></a>[Zwart’s Problem 1: heavy-traffic limit for finite-variance symmetric queues](../mathematics/probability/zwart-symmetric-queues-heavy-traffic-problem-1/README.md#lean)
- <a name="mathematics--probability--zwart-problem-2-fixed-annular-counterexample"></a>[Zwart’s Problem 2: failure of a heavy-traffic process limit for symmetric queues](../mathematics/probability/zwart-problem-2-fixed-annular-counterexample/README.md#lean)

</details>

### Approximation theory and pluripotential theory

- <a name="mathematics--approximation-and-potential-theory--baran-jordan-classification"></a>[Classification of Riemannian Baran metrics by Euclidean Jordan state spaces](../mathematics/approximation-and-potential-theory/baran-jordan-classification/README.md#lean)

### Geometry

<details>
<summary>Papers (8)</summary>

- <a name="mathematics--geometry--symplectic-polar-ehz-capacity-equality"></a>[Equality in the symplectic-polar Ekeland–Hofer–Zehnder capacity product](../mathematics/geometry/symplectic-polar-ehz-capacity-equality/README.md#lean)
- <a name="mathematics--geometry--lu-rowlett-quantum-layer-conjecture"></a>[Proof of the Lu–Rowlett signed mean-curvature conjecture](../mathematics/geometry/lu-rowlett-quantum-layer-conjecture/README.md#lean)
- <a name="mathematics--geometry--semidisk-sharp-peak-heat-flux"></a>[Proof of the Wang–Hoskins–Rachh–Barnett semidisk conjecture](../mathematics/geometry/semidisk-sharp-peak-heat-flux/README.md#lean)
- <a name="mathematics--geometry--regular-nonorientable-orbifold-covers"></a>[Regular nonorientable covers of compact hyperbolic 2-orbifolds](../mathematics/geometry/regular-nonorientable-orbifold-covers/README.md#lean)
- <a name="mathematics--geometry--robin-fundamental-gap-dimension-dichotomy"></a>[Robin fundamental gap: planar lower bound and higher-dimensional collapse](../mathematics/geometry/robin-fundamental-gap-dimension-dichotomy/README.md#lean)
- <a name="mathematics--geometry--capillary-santalo-all-acute"></a>[Sharp capillary Blaschke–Santaló inequality for all acute contact angles](../mathematics/geometry/capillary-santalo-all-acute/README.md#lean)
- <a name="mathematics--geometry--sharp-high-index-steklov-isodiametric-asymptotics"></a>[Sharp high-index Steklov isodiametric asymptotics for planar convex domains](../mathematics/geometry/sharp-high-index-steklov-isodiametric-asymptotics/README.md#lean)
- <a name="mathematics--geometry--virasoro-bott-fractional-distance-two-thresholds"></a>[Two thresholds for fractional Sobolev distance on the Virasoro–Bott circle group](../mathematics/geometry/virasoro-bott-fractional-distance-two-thresholds/README.md#lean)

</details>

<a name="partial-differential-equations"></a>
### Analysis and partial differential equations

<details>
<summary>Papers (13)</summary>

- <a name="mathematics--analysis--minkowski-measurable-jordan-drum-no-second-weyl-coefficient"></a>[A Minkowski-measurable Jordan drum with no second Weyl coefficient](../mathematics/analysis/minkowski-measurable-jordan-drum-no-second-weyl-coefficient/README.md#lean)
- <a name="mathematics--analysis--conical-thin-sheets-position-only"></a>[Concurrent position-only logarithmic energy bound for conical thin sheets](../mathematics/analysis/conical-thin-sheets-position-only/README.md#lean) · Concurrent with Conti and Dondl
- <a name="mathematics--partial-differential-equations--critical-regularity-bgk-waves"></a>[Critical-regularity BGK waves for the periodic Vlasov–Poisson equation](../mathematics/partial-differential-equations/critical-regularity-bgk-waves/README.md#lean)
- <a name="mathematics--analysis--truncated-laplacian-circumradius-dirichlet"></a>[Exact principal eigenvalue of the largest-Hessian operator on convex domains](../mathematics/analysis/truncated-laplacian-circumradius-dirichlet/README.md#lean)
- <a name="mathematics--analysis--schrodinger-strichartz-gaussian-all-five-thresholds"></a>[Gaussian Schrödinger Strichartz thresholds: strict quartic local stability in dimensions 1–4](../mathematics/analysis/schrodinger-strichartz-gaussian-all-five-thresholds/README.md#lean)
- <a name="mathematics--analysis--iwaniec-martin-all-form-sharp-norm"></a>[Higher-form Iwaniec–Martin sharp Hodge reflection norm following Agazzi et al.](../mathematics/analysis/iwaniec-martin-all-form-sharp-norm/README.md#lean) · Extension announced by Agazzi et al.
- <a name="mathematics--analysis--lieb-density-openness"></a>[Lieb’s 1983 question: continuous fermionic density lifting](../mathematics/analysis/lieb-density-openness/README.md#lean)
- <a name="mathematics--analysis--oseen-frank-radial-hedgehog"></a>[Linear stability without global minimality of the Oseen–Frank radial hedgehog](../mathematics/analysis/oseen-frank-radial-hedgehog/README.md#lean)
- <a name="mathematics--partial-differential-equations--born-infeld-bounded-background"></a>[Nonexistence for the Born–Infeld equation with two point charges and a bounded background](../mathematics/partial-differential-equations/born-infeld-bounded-background/README.md#lean)
- <a name="mathematics--analysis--chasman-free-plate-isoperimetric"></a>[Proof of Chasman’s free-plate conjecture at positive tension](../mathematics/analysis/chasman-free-plate-isoperimetric/README.md#lean)
- <a name="mathematics--analysis--klein-gordon-stokes-series-pure-cubic"></a>[Proof of the Klein–Gordon Stokes-series conjecture](../mathematics/analysis/klein-gordon-stokes-series-pure-cubic/README.md#lean)
- <a name="mathematics--partial-differential-equations--planar-sloshing-nodal-count"></a>[Simple spectrum and exact free-surface nodal counts for planar sloshing](../mathematics/partial-differential-equations/planar-sloshing-nodal-count/README.md#lean)
- <a name="mathematics--partial-differential-equations--periodic-benjamin-ono-zero-dispersion-real-l2"></a>[The periodic Benjamin–Ono zero-dispersion limit for arbitrary real L² data](../mathematics/partial-differential-equations/periodic-benjamin-ono-zero-dispersion-real-l2/README.md#lean)

</details>

### Numerical analysis

- <a name="mathematics--numerical-analysis--explicit-runge-kutta-energy-stability"></a>[Runge–Kutta energy stability: unbounded pointwise autonomous order and sharp uniform order-four barrier](../mathematics/numerical-analysis/explicit-runge-kutta-energy-stability/README.md#lean)

## Physics and quantum information

### Quantum information

- <a name="physics--quantum-information--isotropic-steering"></a>[Equality of projective and POVM steering thresholds for high-dimensional isotropic states](../physics/quantum-information/isotropic-steering/README.md#lean)
- <a name="physics--quantum-information--finite-polynomial-separability"></a>[Multipartite polynomial separability obstruction and open missed-state neighborhoods](../physics/quantum-information/finite-polynomial-separability/README.md#lean) · Bipartite result shared with Eriksson
- <a name="physics--quantum-information--thermal-gaussian-schatten-norms"></a>[Sharp Schatten norms and extremizers of heterogeneous bosonic Gaussian channel products](../physics/quantum-information/thermal-gaussian-schatten-norms/README.md#lean) · Overlap with Li · Further review pending

### Statistical mechanics

<details>
<summary>Papers (8)</summary>

- <a name="physics--statistical-mechanics--marginal-xy-algebraic-decay"></a>[Algebraic correlation upper bounds for 2D XY models with inverse-fourth interactions](../physics/statistical-mechanics/marginal-xy-algebraic-decay/README.md#lean)
- <a name="physics--statistical-mechanics--exact-gibbs-fit-divergence"></a>[Counterexample to van Enter–Fernández–Sokal Conjecture 5.1(i) on Gibbs fits](../physics/statistical-mechanics/exact-gibbs-fit-divergence/README.md#lean)
- <a name="physics--statistical-mechanics--rubinstein-duke-zero-field-renewal-gap"></a>[Exact cubic spectral-gap asymptotics of the zero-field Rubinstein–Duke model](../physics/statistical-mechanics/rubinstein-duke-zero-field-renewal-gap/README.md#lean)
- <a name="physics--statistical-mechanics--bose-hubbard-chain-all-temperatures"></a>[Exponential clustering and analytic pressure in the repulsive 1D Bose–Hubbard chain](../physics/statistical-mechanics/bose-hubbard-chain-all-temperatures/README.md#lean)
- <a name="physics--statistical-mechanics--granular-hcs-relative-entropy"></a>[Failure of relative-entropy monotonicity in inelastic hard-sphere gases](../physics/statistical-mechanics/granular-hcs-relative-entropy/README.md#lean)
- <a name="physics--statistical-mechanics--mobile-dipole-thermodynamics"></a>[Hard-core dipoles in an applied field: bulk and shape-dependent thermodynamics](../physics/statistical-mechanics/mobile-dipole-thermodynamics/README.md#lean)
- <a name="physics--statistical-mechanics--sk-pankov-sharp-zero-temp-endpoint-order-linear-pseudogap"></a>[Linear-order pseudogap in the zero-temperature Sherrington–Kirkpatrick model](../physics/statistical-mechanics/sk-pankov-sharp-zero-temp-endpoint-order-linear-pseudogap/README.md#lean)
- <a name="physics--statistical-mechanics--long-range-gaussian-nishimori-coexistence"></a>[Low-temperature order and quenched coexistence on the long-range Gaussian Nishimori line](../physics/statistical-mechanics/long-range-gaussian-nishimori-coexistence/README.md#lean)

</details>

### Mathematical physics

<details>
<summary>Polarons (3)</summary>

- <a name="physics--mathematical-physics--renormalized-bose-polaron-momentum-bounds"></a>[Ground-state momentum bounds for the renormalized Bose polaron](../physics/mathematical-physics/renormalized-bose-polaron-momentum-bounds/README.md#lean)
- <a name="physics--mathematical-physics--fermionic-frohlich-critical-neutral-stability"></a>[Proof of critical-coupling stability for fermionic Fröhlich polarons (U = 2α)](../physics/mathematical-physics/fermionic-frohlich-critical-neutral-stability/README.md#lean)
- <a name="physics--mathematical-physics--froehlich-polaron-minimal-mass-shell-edge"></a>[Tangency and absence of a ground state at the Fröhlich mass-shell edge](../physics/mathematical-physics/froehlich-polaron-minimal-mass-shell-edge/README.md#lean)

</details>

<details>
<summary>Coulomb systems (13)</summary>

- <a name="physics--mathematical-physics--coulomb-radial-support-gap-correction"></a>[Additive ε^(2/3) energy correction for radial two-electron Coulomb support gaps](../physics/mathematical-physics/coulomb-radial-support-gap-correction/README.md#lean)
- <a name="physics--mathematical-physics--two-electron-critical-charge-bound-branch"></a>[All-orders expansion at the critical charge of a two-electron atom](../physics/mathematical-physics/two-electron-critical-charge-bound-branch/README.md#lean)
- <a name="physics--mathematical-physics--spinless-fermionic-density-lifting"></a>[Continuity of the pure and mixed ground-state Levy–Lieb and Lieb functionals](../physics/mathematical-physics/spinless-fermionic-density-lifting/README.md#lean) · Companion to finite-spin lifting
- <a name="physics--mathematical-physics--macroscopic-screening-unconfined-jellium"></a>[Macroscopic electrostatic screening in unconfined quantum jellium](../physics/mathematical-physics/macroscopic-screening-unconfined-jellium/README.md#lean)
- <a name="physics--mathematical-physics--nuclear-contact-instability-coulomb-dispersion"></a>[Nuclear-contact instability of the Coulomb dispersion hierarchy](../physics/mathematical-physics/nuclear-contact-instability-coulomb-dispersion/README.md#lean)
- <a name="physics--mathematical-physics--sharp-overhauser-hartree-fock-threshold"></a>[Overhauser instability: sharp high-density Hartree–Fock temperature exponent](../physics/mathematical-physics/sharp-overhauser-hartree-fock-threshold/README.md#lean)
- <a name="physics--mathematical-physics--pointwise-strong-scott-coulomb-core"></a>[Pointwise strong Scott asymptotics for growing Coulomb cores](../physics/mathematical-physics/pointwise-strong-scott-coulomb-core/README.md#lean)
- <a name="physics--mathematical-physics--uniform-exact-london-law"></a>[Proof of the London dispersion law uniformly over finite hydrogen arrays](../physics/mathematical-physics/uniform-exact-london-law/README.md#lean)
- <a name="physics--mathematical-physics--non-monge-coulomb-quantitative-remainder"></a>[Quantitative Coulomb zero-point remainder for explicit non-Monge data](../physics/mathematical-physics/non-monge-coulomb-quantitative-remainder/README.md#lean)
- <a name="physics--mathematical-physics--coulomb-conditional-sign-lithium-fixed-node"></a>[Strict lithium fixed-node energy penalty for the Hartree–Fock wall](../physics/mathematical-physics/coulomb-conditional-sign-lithium-fixed-node/README.md#lean)
- <a name="physics--mathematical-physics--coulomb-zero-point-nodal-remainder-counterexample"></a>[The next coefficient for a smooth nodal three-dimensional Coulomb density](../physics/mathematical-physics/coulomb-zero-point-nodal-remainder-counterexample/README.md#lean)
- <a name="physics--mathematical-physics--uniform-electronic-axilrod-teller"></a>[Uniform Axilrod–Teller–Muto law for finite hydrogen arrays](../physics/mathematical-physics/uniform-electronic-axilrod-teller/README.md#lean)
- <a name="physics--mathematical-physics--weak-coupling-spin-separated-fermion-signs"></a>[Weak-coupling energy cost of spin-separated fermion signs](../physics/mathematical-physics/weak-coupling-spin-separated-fermion-signs/README.md#lean)

</details>

<details>
<summary>Quantum matter (8)</summary>

- <a name="physics--mathematical-physics--ssh-spinless-quantum-bond-peierls"></a>[Bond dimerization at positive phonon frequency in the spinless SSH chain](../physics/mathematical-physics/ssh-spinless-quantum-bond-peierls/README.md#lean)
- <a name="physics--mathematical-physics--critical-wannier-localization"></a>[Critical Wannier localization at full density and sparse topological obstructions](../physics/mathematical-physics/critical-wannier-localization/README.md#lean)
- <a name="physics--mathematical-physics--bose-hubbard-extreme-spatial-winding"></a>[Extreme spatial winding in the one-dimensional Bose–Hubbard model](../physics/mathematical-physics/bose-hubbard-extreme-spatial-winding/README.md#lean)
- <a name="physics--mathematical-physics--periodic-lennard-jones-stacking"></a>[No mixed periodic stack near the Lennard–Jones HCP–FCC transition](../physics/mathematical-physics/periodic-lennard-jones-stacking/README.md#lean)
- <a name="physics--mathematical-physics--signed-tfim-spectral-width-quantum-gap"></a>[Sharp quantum gap bound for signed transverse-field Ising couplings](../physics/mathematical-physics/signed-tfim-spectral-width-quantum-gap/README.md#lean)
- <a name="physics--mathematical-physics--spinful-filling-one-coulomb-charge-gap"></a>[Uniform charge gap of the spinful filling-one Coulomb lowest Landau level](../physics/mathematical-physics/spinful-filling-one-coulomb-charge-gap/README.md#lean)
- <a name="physics--mathematical-physics--laughlin-gap-slow-positive-magnetic-fields"></a>[Uniform Laughlin contact-parent gap in slowly varying positive magnetic fields](../physics/mathematical-physics/laughlin-gap-slow-positive-magnetic-fields/README.md#lean)
- <a name="physics--mathematical-physics--bose-gas-zero-restricted-spectral-critical-velocity"></a>[Zero restricted spectral Landau critical velocity for homogeneous Bose gases](../physics/mathematical-physics/bose-gas-zero-restricted-spectral-critical-velocity/README.md#lean)

</details>

<details>
<summary>Disorder (2)</summary>

- <a name="physics--mathematical-physics--one-dimensional-anderson-averaged-mott-law"></a>[Exact averaged Mott–Berezinskii coefficient for a class of 1D Anderson models](../physics/mathematical-physics/one-dimensional-anderson-averaged-mott-law/README.md#lean) · Sharp order shared with Barez
- <a name="physics--mathematical-physics--random-displacement-lifshitz-edge"></a>[Lifshitz tails and Poisson edge statistics for the continuum random displacement model](../physics/mathematical-physics/random-displacement-lifshitz-edge/README.md#lean)

</details>

<details>
<summary>Transport (7)</summary>

- <a name="physics--mathematical-physics--steady-planar-wall-to-wall-optimal-heat-transport"></a>[An alternative multiscale proof of the logarithmic bound for steady planar wall-to-wall heat transport](../physics/mathematical-physics/steady-planar-wall-to-wall-optimal-heat-transport/README.md#lean) · Alternative proof
- <a name="physics--mathematical-physics--caflisch-luke-variance-growth"></a>[Caflisch–Luke variance growth in scalar conductor and periodic Stokes models](../physics/mathematical-physics/caflisch-luke-variance-growth/README.md#lean)
- <a name="physics--mathematical-physics--hairer-mattingly-equilibrium-relaxation"></a>[Exact equilibrium relaxation threshold of the Hairer–Mattingly heat chain](../physics/mathematical-physics/hairer-mattingly-equilibrium-relaxation/README.md#lean)
- <a name="physics--mathematical-physics--wilson-u1-exact-arrhenius-exponent"></a>[Exact Poincaré exponent for 2D Wilson U(1) gauge theory](../physics/mathematical-physics/wilson-u1-exact-arrhenius-exponent/README.md#lean)
- <a name="physics--mathematical-physics--finite-flux-anomalous-acoustic-interfaces"></a>[Finite-flux classification of anomalous acoustic interfaces](../physics/mathematical-physics/finite-flux-anomalous-acoustic-interfaces/README.md#lean)
- <a name="physics--mathematical-physics--mori-zwanzig-observed-history"></a>[Mori–Zwanzig reduction: exact observed-history dynamics and memory cutoffs](../physics/mathematical-physics/mori-zwanzig-observed-history/README.md#lean)
- <a name="physics--mathematical-physics--smoluchowski-brownian-tail-rigidity"></a>[Rigidity of exponential-tail limits for Brownian coagulation](../physics/mathematical-physics/smoluchowski-brownian-tail-rigidity/README.md#lean)

</details>

<details>
<summary>Spectral geometry (4)</summary>

- <a name="physics--mathematical-physics--baur-magnetic-dirichlet-annulus-counterexample"></a>[Annular counterexamples to Baur’s magnetic Dirichlet eigenvalue conjecture](../physics/mathematical-physics/baur-magnetic-dirichlet-annulus-counterexample/README.md#lean)
- <a name="physics--mathematical-physics--om-plummer-quadrupole-linear-instability"></a>[Certified quadrupole instability of the Osipkov–Merritt Plummer sphere at unit anisotropy radius](../physics/mathematical-physics/om-plummer-quadrupole-linear-instability/README.md#lean)
- <a name="physics--mathematical-physics--planar-nonmagnetic-vortex-index"></a>[Planar nonmagnetic Ginzburg–Landau vortices: Morse index at most n(n−1)](../physics/mathematical-physics/planar-nonmagnetic-vortex-index/README.md#lean)
- <a name="physics--mathematical-physics--simply-connected-quantum-dot-faber-krahn"></a>[Proof of the quantum-dot Faber–Krahn inequality on simply connected domains](../physics/mathematical-physics/simply-connected-quantum-dot-faber-krahn/README.md#lean)

</details>

## Chemistry

- <a name="chemistry--all-proton-molecular-coulomb-nonconvexity"></a>[A negative-hydrogen-dimer construction for molecular Coulomb energy nonconvexity](../chemistry/all-proton-molecular-coulomb-nonconvexity/README.md#lean) · Alternative construction
- <a name="chemistry--hartree-fock-kinetic-energy"></a>[Counterexample to the Crisostomo–Levy–Burke kinetic-energy conjecture](../chemistry/hartree-fock-kinetic-energy/README.md#lean)
