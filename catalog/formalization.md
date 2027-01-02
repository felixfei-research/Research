[Research](../README.md) / [All papers](index.md)

<a name="formalization-materials"></a>

# Lean proofs

<a name="hausdorff-measure-and-the-occupation-identity"></a>

## [Critical fractional Brownian ranges and Talagrand’s gauge](../mathematics/probability/critical-fbm-exact-hausdorff-gauge/lean/README.md)

At the critical dimension $Hd=N$, the [main declaration](../mathematics/probability/critical-fbm-exact-hausdorff-gauge/lean/CriticalRange/LiteralCriticalManuscriptFull.lean) takes a realization of the specified Gaussian law and proves that Hausdorff measure at the critical gauge is a positive deterministic multiple of occupation measure, simultaneously for all Borel sets. The [audit](../mathematics/probability/critical-fbm-exact-hausdorff-gauge/lean/AuditMainManuscript.lean) lists the declarations to check.

## Spin systems and magnetic translations

**[Algebraic correlation bound for the planar XY model](../physics/statistical-mechanics/marginal-xy-algebraic-decay/lean-gibbs-decay/README.md).** The finite-volume estimate is stated for the normalized angular Gibbs measure. Its exponent and prefactor are uniform over free square-lattice subsets and square tori under the inverse-fourth envelope.

**[Uniform charge gap in the Coulomb lowest Landau level](../physics/mathematical-physics/spinful-filling-one-coulomb-charge-gap/lean-entire-physical-square-LLL/README.md).** The formal proof uses Périce’s complete square-torus basis to establish a positive lower bound for charge activation at filling one, uniform in large flux and valid over all spin sectors at zero Zeeman energy.

## Theorem statements and hypotheses

**Statement correspondence.** The [Coulomb counterexample](../chemistry/hartree-fock-kinetic-energy/lean/README.md) separates the [definitions](../chemistry/hartree-fock-kinetic-energy/lean/StatementAudit.lean) from the [existence theorem](../chemistry/hartree-fock-kinetic-energy/lean/Research/HFFullCounterexample.lean). The [quantum Pascal proof](../mathematics/quantum-pascal-conjecture/lean/README.md) includes the correspondence with the original character order.

**External inputs.** The [symplectic rigidity proof](../mathematics/geometry/symplectic-polar-ehz-capacity-equality/lean-planar-santalo-reduction/README.md) takes six facts about capacity as inputs. The [neutral Fröhlich stability proof](../physics/mathematical-physics/fermionic-frohlich-critical-neutral-stability/lean-physical-neutral-stability/README.md) proves the ordinary mixed-spin kinetic Lieb–Thirring inequality with a nonsharp constant, the physical self-adjoint Hamiltonian stability bound for U≥2α, and the finite neutral thermodynamic limit. Nonneutral thermodynamic limits and UV-cutoff convergence are not asserted. The [uniform London law](../physics/mathematical-physics/uniform-exact-london-law/lean-physical-london-law/README.md) covers both sides of the variational bound on the weak H¹ domain and the actual self-adjoint physical Hamiltonian graph, real-resolvent spectral infimum identification, and uniform total-spin and unrestricted London spectral law. The [free-plate variational comparison](../mathematics/analysis/chasman-free-plate-isoperimetric/lean/README.md) proves unconditional same-volume comparison with ball rigidity and the entire normalized first weak eigenspace as the unique degree-one coordinate span of a common regular Bessel profile. It uses the actual weak-H² Rayleigh graph; a separate equivalence to a classical operator domain is not formalized.

## Proofs by subject

For projects with several packages, the title identifies the paper. Each package specifies the formalized statements, assumptions and replay procedure.

<!-- inventory -->

## Mathematics

### Probability and stochastic analysis

<details>
<summary><a name="mathematics--probability--integrated-fbm-strict-persistence"></a><a name="mathematics--probability--integrated-random-walk-finite-variance"></a><a name="mathematics--probability--profeta-simon-discrete-stable-persistence-and-meander"></a><a name="mathematics--probability--xu-schwarz-vicious-accelerating-walkers"></a>Persistence (4)</summary>

- [Normalized Lamperti spectral product tails and strict rate comparison](../mathematics/probability/integrated-fbm-strict-persistence/README.md#lean)
- [Exact n⁻¹⁄⁴ persistence of integrated random walks under finite variance](../mathematics/probability/integrated-random-walk-finite-variance/README.md#lean) · 3 packages
- [Positive Hermite steering for integrated random walks](../mathematics/probability/profeta-simon-discrete-stable-persistence-and-meander/README.md#lean)
- [Proof of the Xu–Schwarz persistence bound for vicious accelerating walkers](../mathematics/probability/xu-schwarz-vicious-accelerating-walkers/README.md#lean) · 5 packages

</details>

<details>
<summary><a name="mathematics--probability--critical-fbm-exact-hausdorff-gauge"></a><a name="mathematics--probability--lyons-ni-stopped-brownian-signature-determinacy"></a><a name="mathematics--probability--brownian-membranes"></a><a name="mathematics--probability--brownian-span-gaps"></a><a name="mathematics--probability--brownian-wedge-occupation"></a><a name="mathematics--probability--branching-brownian-angular-integrability"></a>Random paths (6)</summary>

- [Critical fractional Brownian ranges and the Borel occupation identity](../mathematics/probability/critical-fbm-exact-hausdorff-gauge/README.md#lean)
- [Expected signatures determine stopped Brownian signature laws](../mathematics/probability/lyons-ni-stopped-brownian-signature-determinacy/README.md#lean) · 4 packages
- [Atar–Budhiraja problems 1a and 1b: Brownian membranes without strong solutions](../mathematics/probability/brownian-membranes/README.md#lean) · 2 packages
- [Brownian span set: boundary dimension 1/2 and ranked-gap exponent −2](../mathematics/probability/brownian-span-gaps/README.md#lean) · 6 packages
- [Boundary flux and normalization for Brownian wedge occupation](../mathematics/probability/brownian-wedge-occupation/README.md#lean)
- [Sharp angular integrability for the derivative martingale of branching Brownian motion](../mathematics/probability/branching-brownian-angular-integrability/README.md#lean) · 4 packages

</details>

<details>
<summary><a name="mathematics--probability--axis-biased-tagged-exclusion"></a><a name="mathematics--probability--one-dimensional-finite-range-tagged-exclusion"></a><a name="mathematics--probability--one-dimensional-long-jump-tagged-exclusion"></a><a name="mathematics--probability--fa1f-local-equilibrium-all-densities"></a><a name="mathematics--probability--asymmetric-metasep-hydrodynamics"></a>Interacting particles (5)</summary>

- [Native actual full finite-range tagged Brownian weak FCLT on one genuine global cadlag metric of compatible integer-horizon J1 restrictions, continuous-target ordinary local-J1 implication, literal strict covariance; 2354 distinct modules (2355 verification events), 5250 audited declarations; no external weak theorem](../mathematics/probability/axis-biased-tagged-exclusion/README.md#lean) · 2 packages
- [Native full ordinary tagged finite-range 1D exclusion theorem: scalar J1, positive variance and covariance; 1080 new 1D modules, 2704 new audits plus unchanged rank-flux core](../mathematics/probability/one-dimensional-finite-range-tagged-exclusion/README.md#lean)
- [Tagged-particle invariance principles for 1D long-range asymmetric exclusion](../mathematics/probability/one-dimensional-long-jump-tagged-exclusion/README.md#lean) · 3 packages
- [Complete original FA-1f local equilibrium at all densities; 37 new verified Lean modules](../mathematics/probability/fa1f-local-equilibrium-all-densities/README.md#lean) · 5 packages
- [Finite-ring directional determinant in maximal-entropy exclusion](../mathematics/probability/asymmetric-metasep-hydrodynamics/README.md#lean)

</details>

<details>
<summary><a name="mathematics--probability--mueller-tribe-second-moment-boundary"></a><a name="mathematics--probability--hardy-critical-stochastic-heat-averages"></a><a name="mathematics--probability--critical-stochastic-wave-moment-blowup"></a><a name="mathematics--probability--compact-real-tree-cover-local-times"></a><a name="mathematics--probability--critical-gw-cover-time-moments"></a><a name="mathematics--probability--makowiec-critical-disorder-spanning-tree-local-limit"></a><a name="mathematics--probability--chk-unscaled-gasket-cell-limit-clock"></a><a name="mathematics--probability--kennedy-rotated-lattice-harmonic-measure"></a><a name="mathematics--probability--klinger-pushy-bethe"></a><a name="mathematics--probability--idla-planar-positive-axis"></a>Random media (10)</summary>

- [Mueller–Tribe uniqueness at the Hardy boundary and nonexistence beyond it](../mathematics/probability/mueller-tribe-second-moment-boundary/README.md#lean) · 3 packages
- [Critical spatial averages of the stochastic heat equation at the Hardy threshold](../mathematics/probability/hardy-critical-stochastic-heat-averages/README.md#lean) · 3 packages
- [Sharp superthreshold moment blowup for the 3D stochastic wave equation](../mathematics/probability/critical-stochastic-wave-moment-blowup/README.md#lean) · 2 packages
- [Equivalence of cover time and positive local times on compact real trees](../mathematics/probability/compact-real-tree-cover-local-times/README.md#lean) · 2 packages
- [Convergence of cover-time moments for critical Galton–Watson trees](../mathematics/probability/critical-gw-cover-time-moments/README.md#lean) · 3 packages
- [Local limit of random spanning trees at critical disorder](../mathematics/probability/makowiec-critical-disorder-spanning-tree-local-limit/README.md#lean) · 6 packages
- [Sierpiński gaskets: unscaled cell limits and exact clock constants](../mathematics/probability/chk-unscaled-gasket-cell-limit-clock/README.md#lean) · 3 packages
- [Finite directional corrections in Kennedy’s formula](../mathematics/probability/kennedy-rotated-lattice-harmonic-measure/README.md#lean)
- [Complete original pushy random walk on the regular Bethe tree; 131 new verified Lean modules](../mathematics/probability/klinger-pushy-bethe/README.md#lean) · 2 packages
- [Filled-radius comparison and stack counts for planar internal DLA](../mathematics/probability/idla-planar-positive-axis/README.md#lean)

</details>

<details>
<summary><a name="mathematics--probability--joint-bulk-wigner-polynomial-folding"></a><a name="mathematics--probability--near-critical-poisson-gw-no-ac-spectrum"></a><a name="mathematics--probability--spherical-fisher-hartwig-fusion-and-chaos"></a><a name="mathematics--probability--fully-collapsed-ginibre-wall"></a>Spectra (4)</summary>

- [Paired compression for Wigner polynomial pencils](../mathematics/probability/joint-bulk-wigner-polynomial-folding/README.md#lean)
- [No quenched absolutely continuous spectrum on near-critical Poisson Galton–Watson trees](../mathematics/probability/near-critical-poisson-gw-no-ac-spectrum/README.md#lean) · 2 packages
- [Fixed-shape Fisher–Hartwig fusion and negative-power Gaussian chaos in the spherical ensemble](../mathematics/probability/spherical-fisher-hartwig-fusion-and-chaos/README.md#lean) · 4 packages
- [Free energy and microscopic limits at a collapsed Ginibre wall](../mathematics/probability/fully-collapsed-ginibre-wall/README.md#lean) · 12 packages

</details>

<details>
<summary><a name="mathematics--probability--sharp-wasserstein-clt-coefficients"></a><a name="mathematics--probability--zwart-symmetric-queues-heavy-traffic-problem-1"></a><a name="mathematics--probability--zwart-problem-2-fixed-annular-counterexample"></a>Limit laws (3)</summary>

- [Exact p-Wasserstein asymptotics in the multivariate central limit theorem at every lattice rank](../mathematics/probability/sharp-wasserstein-clt-coefficients/README.md#lean) · 6 packages
- [Zwart’s Problem 1: heavy-traffic limit for finite-variance symmetric queues](../mathematics/probability/zwart-symmetric-queues-heavy-traffic-problem-1/README.md#lean) · 4 packages
- [Zwart’s Problem 2: failure of a heavy-traffic process limit for symmetric queues](../mathematics/probability/zwart-problem-2-fixed-annular-counterexample/README.md#lean) · 3 packages

</details>

<a name="partial-differential-equations"></a>
### Analysis and partial differential equations

<details>
<summary><a name="mathematics--analysis--lieb-density-openness"></a><a name="mathematics--analysis--chasman-free-plate-isoperimetric"></a><a name="mathematics--analysis--minkowski-measurable-jordan-drum-no-second-weyl-coefficient"></a><a name="mathematics--analysis--truncated-laplacian-circumradius-dirichlet"></a><a name="mathematics--analysis--iwaniec-martin-all-form-sharp-norm"></a><a name="mathematics--analysis--klein-gordon-stokes-series-pure-cubic"></a><a name="mathematics--analysis--schrodinger-strichartz-gaussian-all-five-thresholds"></a><a name="mathematics--analysis--oseen-frank-radial-hedgehog"></a><a name="mathematics--analysis--conical-thin-sheets-position-only"></a><a name="mathematics--partial-differential-equations--planar-sloshing-nodal-count"></a><a name="mathematics--partial-differential-equations--periodic-benjamin-ono-zero-dispersion-real-l2"></a><a name="mathematics--partial-differential-equations--critical-regularity-bgk-waves"></a><a name="mathematics--partial-differential-equations--born-infeld-bounded-background"></a>Proofs by project (13)</summary>

- [Continuous density lifting and homotopy for finite-spin states](../mathematics/analysis/lieb-density-openness/README.md#lean)
- [Free-plate isoperimetric inequality and complete first weak eigenspace](../mathematics/analysis/chasman-free-plate-isoperimetric/README.md#lean)
- [Complete original Minkowski-measurable Jordan drum theorem; 107 new verified Lean modules](../mathematics/analysis/minkowski-measurable-jordan-drum-no-second-weyl-coefficient/README.md#lean) · 5 packages
- [Complete original largest-Hessian circumradius and critical Dirichlet theorem; 18 new verified Lean modules](../mathematics/analysis/truncated-laplacian-circumradius-dirichlet/README.md#lean) · 12 packages
- [Complete Euclidean Hodge reflection theorem: sharp real and complex Lp norm in all nontrivial form degrees; 69 new native modules](../mathematics/analysis/iwaniec-martin-all-form-sharp-norm/README.md#lean) · Extension announced by Agazzi et al.
- [Actual pure-cubic Stokes coefficient and nonvanishing](../mathematics/analysis/klein-gordon-stokes-series-pure-cubic/README.md#lean) · 15 packages
- [Gaussian Strichartz quartics in dimensions two to four](../mathematics/analysis/schrodinger-strichartz-gaussian-all-five-thresholds/README.md#lean)
- [Complete Oseen–Frank radial hedgehog theorem: strict linear stability and H¹-local nonminimality; 53 new native modules](../mathematics/analysis/oseen-frank-radial-hedgehog/README.md#lean)
- [Rim flux and the Gauss-map obstruction for conical sheets](../mathematics/analysis/conical-thin-sheets-position-only/README.md#lean) · Concurrent with Conti and Dondl
- [Simple spectrum and exact free-surface nodal counts for planar sloshing](../mathematics/partial-differential-equations/planar-sloshing-nodal-count/README.md#lean) · 3 packages
- [Weak shift words in the periodic Benjamin–Ono limit](../mathematics/partial-differential-equations/periodic-benjamin-ono-zero-dispersion-real-l2/README.md#lean)
- [Critical-regularity BGK waves for the periodic Vlasov–Poisson equation](../mathematics/partial-differential-equations/critical-regularity-bgk-waves/README.md#lean) · 4 packages
- [Born–Infeld axial cancellation and dipole estimates](../mathematics/partial-differential-equations/born-infeld-bounded-background/README.md#lean)

</details>

### Geometry

<details>
<summary><a name="mathematics--geometry--robin-fundamental-gap-dimension-dichotomy"></a><a name="mathematics--geometry--sharp-high-index-steklov-isodiametric-asymptotics"></a><a name="mathematics--geometry--semidisk-sharp-peak-heat-flux"></a><a name="mathematics--geometry--symplectic-polar-ehz-capacity-equality"></a><a name="mathematics--geometry--capillary-santalo-all-acute"></a><a name="mathematics--geometry--virasoro-bott-fractional-distance-two-thresholds"></a><a name="mathematics--geometry--lu-rowlett-quantum-layer-conjecture"></a><a name="mathematics--geometry--regular-nonorientable-orbifold-covers"></a>Proofs by project (8)</summary>

- [Complete original Robin fundamental gap dimension dichotomy; 714 new verified Lean modules](../mathematics/geometry/robin-fundamental-gap-dimension-dichotomy/README.md#lean) · 7 packages
- [Complete original sharp high-index Steklov isodiametric asymptotics; 125 new verified Lean modules](../mathematics/geometry/sharp-high-index-steklov-isodiametric-asymptotics/README.md#lean) · 2 packages
- [Complete original sharp semidisk peak heat flux; 119 new verified Lean modules](../mathematics/geometry/semidisk-sharp-peak-heat-flux/README.md#lean) · 4 packages
- [Equality in the Ekeland–Hofer–Zehnder capacity product inequality for symplectic polar pairs](../mathematics/geometry/symplectic-polar-ehz-capacity-equality/README.md#lean) · 2 packages
- [Horizontal comparison and fiber bounds for the capillary Santaló inequality](../mathematics/geometry/capillary-santalo-all-acute/README.md#lean)
- [Complete original Virasoro–Bott fractional distance two thresholds; 39 new verified Lean modules](../mathematics/geometry/virasoro-bott-fractional-distance-two-thresholds/README.md#lean) · 7 packages
- [Original conformal-end reduction, critical scale escape and analytic harmonic contradiction](../mathematics/geometry/lu-rowlett-quantum-layer-conjecture/README.md#lean) · 3 packages
- [Regular nonorientable covers of compact hyperbolic 2-orbifolds](../mathematics/geometry/regular-nonorientable-orbifold-covers/README.md#lean) · 7 packages

</details>

### Numerical analysis

<a name="mathematics--numerical-analysis--explicit-runge-kutta-energy-stability"></a>

- [Complete original five-theorem Runge–Kutta energy stability; 32 new verified Lean modules](../mathematics/numerical-analysis/explicit-runge-kutta-energy-stability/README.md#lean) · 7 packages

### Approximation theory and pluripotential theory

<a name="mathematics--approximation-and-potential-theory--baran-jordan-classification"></a>

- [Classification of Riemannian Baran metrics by Euclidean Jordan state spaces](../mathematics/approximation-and-potential-theory/baran-jordan-classification/README.md#lean) · 6 packages

### Algebra and combinatorics

<a name="mathematics--quantum-pascal-conjecture"></a>

- [Quantum Pascal and the original character order](../mathematics/quantum-pascal-conjecture/README.md#lean)

### Information theory

### Theoretical computer science

## Physics and quantum information

### Statistical mechanics

<details>
<summary><a name="physics--statistical-mechanics--sk-pankov-sharp-zero-temp-endpoint-order-linear-pseudogap"></a><a name="physics--statistical-mechanics--mobile-dipole-thermodynamics"></a><a name="physics--statistical-mechanics--marginal-xy-algebraic-decay"></a><a name="physics--statistical-mechanics--rubinstein-duke-zero-field-renewal-gap"></a><a name="physics--statistical-mechanics--granular-hcs-relative-entropy"></a><a name="physics--statistical-mechanics--exact-gibbs-fit-divergence"></a><a name="physics--statistical-mechanics--bose-hubbard-chain-all-temperatures"></a><a name="physics--statistical-mechanics--long-range-gaussian-nishimori-coexistence"></a>Proofs by project (8)</summary>

- [Parisi endpoint orders and the cavity law under analytic and probabilistic hypotheses](../physics/statistical-mechanics/sk-pankov-sharp-zero-temp-endpoint-order-linear-pseudogap/README.md#lean)
- [Shape-dependent thermodynamic limit for mobile hard-core dipoles in an applied field](../physics/statistical-mechanics/mobile-dipole-thermodynamics/README.md#lean) · 3 packages
- [Algebraic correlation bound for the normalized planar XY Gibbs law](../physics/statistical-mechanics/marginal-xy-algebraic-decay/README.md#lean) · 2 packages
- [Actual occupation mixing, rank stopping, and cubic path concentration for Rubinstein–Duke](../physics/statistical-mechanics/rubinstein-duke-zero-field-renewal-gap/README.md#lean) · 4 packages
- [Failure of relative-entropy monotonicity for inelastic hard spheres at every restitution coefficient in (0, 1)](../physics/statistical-mechanics/granular-hcs-relative-entropy/README.md#lean) · 6 packages
- [Counterexample to van Enter–Fernández–Sokal Conjecture 5.1(i) on Gibbs fits](../physics/statistical-mechanics/exact-gibbs-fit-divergence/README.md#lean) · 7 packages
- [Exponential clustering and analytic pressure in the repulsive 1D Bose–Hubbard chain](../physics/statistical-mechanics/bose-hubbard-chain-all-temperatures/README.md#lean) · 5 packages
- [Low-temperature order and quenched coexistence on the long-range Gaussian Nishimori line](../physics/statistical-mechanics/long-range-gaussian-nishimori-coexistence/README.md#lean) · 3 packages

</details>

### Mathematical physics

<details>
<summary><a name="physics--mathematical-physics--caflisch-luke-variance-growth"></a><a name="physics--mathematical-physics--hairer-mattingly-equilibrium-relaxation"></a><a name="physics--mathematical-physics--mori-zwanzig-observed-history"></a><a name="physics--mathematical-physics--wilson-u1-exact-arrhenius-exponent"></a><a name="physics--mathematical-physics--smoluchowski-brownian-tail-rigidity"></a><a name="physics--mathematical-physics--finite-flux-anomalous-acoustic-interfaces"></a><a name="physics--mathematical-physics--steady-planar-wall-to-wall-optimal-heat-transport"></a>Transport (7)</summary>

- [Caflisch–Luke divergence in periodic Stokes suspensions and variance growth in the scalar conductor model](../physics/mathematical-physics/caflisch-luke-variance-growth/README.md#lean) · 3 packages
- [Exact equilibrium relaxation threshold of the Hairer–Mattingly heat chain](../physics/mathematical-physics/hairer-mattingly-equilibrium-relaxation/README.md#lean) · 7 packages
- [Mori–Zwanzig reduction: exact observed-history dynamics and memory cutoffs](../physics/mathematical-physics/mori-zwanzig-observed-history/README.md#lean) · 28 packages
- [Exact Poincaré exponent for 2D Wilson U(1) gauge theory](../physics/mathematical-physics/wilson-u1-exact-arrhenius-exponent/README.md#lean) · 2 packages
- [Reciprocal Laplace transform rigidity in Brownian coagulation](../physics/mathematical-physics/smoluchowski-brownian-tail-rigidity/README.md#lean)
- [Collision spectrum and Schur correction at acoustic interfaces](../physics/mathematical-physics/finite-flux-anomalous-acoustic-interfaces/README.md#lean)
- [Multiscale logarithmic lower estimates for planar heat transport](../physics/mathematical-physics/steady-planar-wall-to-wall-optimal-heat-transport/README.md#lean) · Alternative proof

</details>

<details>
<summary><a name="physics--mathematical-physics--fermionic-frohlich-critical-neutral-stability"></a><a name="physics--mathematical-physics--froehlich-polaron-minimal-mass-shell-edge"></a><a name="physics--mathematical-physics--renormalized-bose-polaron-momentum-bounds"></a>Polarons (3)</summary>

- [Fröhlich stability at and above neutrality and finite neutral thermodynamic limit](../physics/mathematical-physics/fermionic-frohlich-critical-neutral-stability/README.md#lean) · 2 packages
- [Tangency and absence of a ground state at the Fröhlich mass-shell edge](../physics/mathematical-physics/froehlich-polaron-minimal-mass-shell-edge/README.md#lean) · 2 packages
- [Acoustic and momentum estimates for the Bose polaron](../physics/mathematical-physics/renormalized-bose-polaron-momentum-bounds/README.md#lean)

</details>

<details>
<summary><a name="physics--mathematical-physics--one-dimensional-anderson-averaged-mott-law"></a><a name="physics--mathematical-physics--random-displacement-lifshitz-edge"></a>Disorder (2)</summary>

- [Exact averaged Mott–Berezinskii coefficient for a class of 1D Anderson models](../physics/mathematical-physics/one-dimensional-anderson-averaged-mott-law/README.md#lean) · Sharp order shared with Barez · 2 packages
- [Lifshitz tails and Poisson edge statistics for the continuum random displacement model](../physics/mathematical-physics/random-displacement-lifshitz-edge/README.md#lean) · 6 packages

</details>

<details>
<summary><a name="physics--mathematical-physics--spinful-filling-one-coulomb-charge-gap"></a><a name="physics--mathematical-physics--laughlin-gap-slow-positive-magnetic-fields"></a><a name="physics--mathematical-physics--bose-gas-zero-restricted-spectral-critical-velocity"></a><a name="physics--mathematical-physics--signed-tfim-spectral-width-quantum-gap"></a><a name="physics--mathematical-physics--ssh-spinless-quantum-bond-peierls"></a><a name="physics--mathematical-physics--bose-hubbard-extreme-spatial-winding"></a><a name="physics--mathematical-physics--critical-wannier-localization"></a><a name="physics--mathematical-physics--periodic-lennard-jones-stacking"></a>Quantum matter (8)</summary>

- [Complete physical square-torus LLL charge activation and linear doping; 36 new verified Lean modules](../physics/mathematical-physics/spinful-filling-one-coulomb-charge-gap/README.md#lean) · 6 packages
- [Coefficient and wedge-transport estimates for the Laughlin contact parent](../physics/mathematical-physics/laughlin-gap-slow-positive-magnetic-fields/README.md#lean)
- [A bounded occupied momentum sector in the Bose gas](../physics/mathematical-physics/bose-gas-zero-restricted-spectral-critical-velocity/README.md#lean)
- [Full signed transverse-field Ising sharp gap, asymptotic saturation and critical-width limit](../physics/mathematical-physics/signed-tfim-spectral-width-quantum-gap/README.md#lean) · 2 packages
- [Finite-mesh sign folding and seam reflection in the SSH chain](../physics/mathematical-physics/ssh-spinless-quantum-bond-peierls/README.md#lean)
- [Winding histories and finite Dyson coefficients in the Bose–Hubbard chain](../physics/mathematical-physics/bose-hubbard-extreme-spatial-winding/README.md#lean)
- [Critical Wannier localization at full density and sparse topological obstructions](../physics/mathematical-physics/critical-wannier-localization/README.md#lean) · 6 packages
- [Cyclic defects and coherent stacking inequalities](../physics/mathematical-physics/periodic-lennard-jones-stacking/README.md#lean)

</details>

<details>
<summary><a name="physics--mathematical-physics--uniform-exact-london-law"></a><a name="physics--mathematical-physics--uniform-electronic-axilrod-teller"></a><a name="physics--mathematical-physics--pointwise-strong-scott-coulomb-core"></a><a name="physics--mathematical-physics--macroscopic-screening-unconfined-jellium"></a><a name="physics--mathematical-physics--sharp-overhauser-hartree-fock-threshold"></a><a name="physics--mathematical-physics--spinless-fermionic-density-lifting"></a><a name="physics--mathematical-physics--coulomb-zero-point-nodal-remainder-counterexample"></a><a name="physics--mathematical-physics--coulomb-radial-support-gap-correction"></a><a name="physics--mathematical-physics--non-monge-coulomb-quantitative-remainder"></a><a name="physics--mathematical-physics--nuclear-contact-instability-coulomb-dispersion"></a><a name="physics--mathematical-physics--two-electron-critical-charge-bound-branch"></a><a name="physics--mathematical-physics--coulomb-conditional-sign-lithium-fixed-node"></a><a name="physics--mathematical-physics--weak-coupling-spin-separated-fermion-signs"></a>Coulomb systems (13)</summary>

- [Uniform two-sided London law for the physical self-adjoint many-body Hamiltonian](../physics/mathematical-physics/uniform-exact-london-law/README.md#lean) · 3 packages
- [The Axilrod–Teller–Muto triangle factor](../physics/mathematical-physics/uniform-electronic-axilrod-teller/README.md#lean)
- [Physical Strong Scott comparison with Thomas–Fermi existence via the direct method](../physics/mathematical-physics/pointwise-strong-scott-coulomb-core/README.md#lean) · 18 packages
- [Macroscopic conductor energy and weak jellium response](../physics/mathematical-physics/macroscopic-screening-unconfined-jellium/README.md#lean)
- [The Overhauser critical temperature in high-density Coulomb Hartree–Fock jellium: sharp logarithmic asymptotics](../physics/mathematical-physics/sharp-overhauser-hartree-fock-threshold/README.md#lean) · 2 packages
- [Complete original Garrigue lifting and ground-functional continuity; 156 new verified Lean modules](../physics/mathematical-physics/spinless-fermionic-density-lifting/README.md#lean) · Companion to finite-spin lifting · 5 packages
- [Fractional cuts and marginal repair for the nodal Coulomb model](../physics/mathematical-physics/coulomb-zero-point-nodal-remainder-counterexample/README.md#lean)
- [Radial slack estimates for Coulomb support gaps](../physics/mathematical-physics/coulomb-radial-support-gap-correction/README.md#lean)
- [Quantitative Coulomb zero-point remainder for explicit non-Monge data](../physics/mathematical-physics/non-monge-coulomb-quantitative-remainder/README.md#lean) · 3 packages
- [Reference calibration and inverse estimates for nuclear contact](../physics/mathematical-physics/nuclear-contact-instability-coulomb-dispersion/README.md#lean)
- [All-orders expansion at the critical charge of a two-electron atom](../physics/mathematical-physics/two-electron-critical-charge-bound-branch/README.md#lean) · 3 packages
- [Wall cusp and ground-space penalty for lithium](../physics/mathematical-physics/coulomb-conditional-sign-lithium-fixed-node/README.md#lean)
- [Weak-coupling energy cost of spin-separated fermion signs](../physics/mathematical-physics/weak-coupling-spin-separated-fermion-signs/README.md#lean) · 2 packages

</details>

<details>
<summary><a name="physics--mathematical-physics--simply-connected-quantum-dot-faber-krahn"></a><a name="physics--mathematical-physics--baur-magnetic-dirichlet-annulus-counterexample"></a><a name="physics--mathematical-physics--planar-nonmagnetic-vortex-index"></a><a name="physics--mathematical-physics--om-plummer-quadrupole-linear-instability"></a>Spectral geometry (4)</summary>

- [Proof of the quantum-dot Faber–Krahn inequality on simply connected domains](../physics/mathematical-physics/simply-connected-quantum-dot-faber-krahn/README.md#lean) · 5 packages
- [Complete original Baur annulus counterexample; 69 new verified Lean modules](../physics/mathematical-physics/baur-magnetic-dirichlet-annulus-counterexample/README.md#lean) · 2 packages
- [Profile and variational bounds for planar vortices](../physics/mathematical-physics/planar-nonmagnetic-vortex-index/README.md#lean)
- [Turning chart and signed response in the Plummer model](../physics/mathematical-physics/om-plummer-quadrupole-linear-instability/README.md#lean)

</details>

### Quantum information

<details>
<summary><a name="physics--quantum-information--isotropic-steering"></a><a name="physics--quantum-information--finite-polynomial-separability"></a><a name="physics--quantum-information--thermal-gaussian-schatten-norms"></a>Proofs by project (3)</summary>

- [Equality of projective and POVM steering thresholds for high-dimensional isotropic states](../physics/quantum-information/isotropic-steering/README.md#lean) · 3 packages
- [Complete original four-part Chen–Đoković separability theorem; 30 new verified Lean modules](../physics/quantum-information/finite-polynomial-separability/README.md#lean) · Bipartite result shared with Eriksson · 10 packages
- [Sharp Schatten norms and extremizers of heterogeneous bosonic Gaussian channel products](../physics/quantum-information/thermal-gaussian-schatten-norms/README.md#lean) · Overlap with Li · Further review pending · 3 packages

</details>

## Chemistry

<details>
<summary><a name="chemistry--hartree-fock-kinetic-energy"></a><a name="chemistry--all-proton-molecular-coulomb-nonconvexity"></a>Proofs by project (2)</summary>

- [Existence of a four-centre Coulomb counterexample](../chemistry/hartree-fock-kinetic-energy/README.md#lean)
- [A negative-hydrogen-dimer construction for molecular Coulomb energy nonconvexity](../chemistry/all-proton-molecular-coulomb-nonconvexity/README.md#lean) · Alternative construction · 2 packages

</details>

<!-- /inventory -->
