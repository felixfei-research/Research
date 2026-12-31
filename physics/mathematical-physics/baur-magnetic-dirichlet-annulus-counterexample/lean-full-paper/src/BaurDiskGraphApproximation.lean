import BaurDiskGramMinmax

/-! Form-graph approximation of three actual disk eigenstates implies
their mass/energy Gram approximation. All ambient vectors and derivative
components are actual L² spaces on the physical disk. The remaining
external inputs are the eigenstate identities and the core-density
approximation, not a Rayleigh comparison or Gram-entry estimate. -/
set_option maxHeartbeats 7000000
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal BigOperators ComplexConjugate Topology
namespace BaurAnnulus
abbrev ActualDiskL2 (B:ℝ):=Lp ℂ 2 (actualDiskMeasure B)
variable {ι:Type*} [Fintype ι]

def actualDiskModeLp (B:ℝ) (hB:0<B) (label:ι→ℤ) (v:ι→ℝ→ℂ)
    (hv:∀ i,ActualDiskComplexCore (v i)):ActualDiskL2 B:=
  (actual_disk_finite_mode_memLp B hB label v hv).toLp _

def actualDiskMagneticLp (B:ℝ) (hB:0<B) (label:ι→ℤ) (v:ι→ℝ→ℂ)
    (hv:∀ i,ActualDiskComplexCore (v i)) (q:ℂ):ActualDiskL2 B:=
  (actual_disk_finite_magnetic_memLp B hB label v hv q).toLp _

theorem actual_disk_mode_Lp_ae (B:ℝ) (hB:0<B) (label:ι→ℤ) (v:ι→ℝ→ℂ)
    (hv:∀ i,ActualDiskComplexCore (v i)):
    (actualDiskModeLp B hB label v hv:ℂ→ℂ)=ᵐ[actualDiskMeasure B] actualDiskFiniteMode B label v:=
  (actual_disk_finite_mode_memLp B hB label v hv).coeFn_toLp

theorem actual_disk_magnetic_Lp_ae (B:ℝ) (hB:0<B) (label:ι→ℤ) (v:ι→ℝ→ℂ)
    (hv:∀ i,ActualDiskComplexCore (v i)) (q:ℂ):
    (actualDiskMagneticLp B hB label v hv q:ℂ→ℂ)=ᵐ[actualDiskMeasure B]
      (fun z=>actualMagneticDirectional B (actualDiskFiniteMode B label v) z q):=
  (actual_disk_finite_magnetic_memLp B hB label v hv q).coeFn_toLp

theorem actual_disk_basis_mass_inner (B:ℝ) (hB:0<B) (label:ι→ℤ) (a:Fin 3→ι→ℝ→ℂ)
    (ha:∀ j i,ActualDiskComplexCore (a j i)) (i j:Fin 3):
    actualDiskBasisMassGram B label a i j=
      inner ℂ (actualDiskModeLp B hB label (a i) (ha i)) (actualDiskModeLp B hB label (a j) (ha j)):=by
  rw [L2.inner_def]
  unfold actualDiskBasisMassGram
  apply integral_congr_ae
  filter_upwards [actual_disk_mode_Lp_ae B hB label (a i) (ha i),
    actual_disk_mode_Lp_ae B hB label (a j) (ha j)] with z hi hj
  rw [hi,hj,RCLike.inner_apply']

theorem actual_disk_basis_magnetic_inner (B:ℝ) (hB:0<B) (label:ι→ℤ) (a:Fin 3→ι→ℝ→ℂ)
    (ha:∀ j i,ActualDiskComplexCore (a j i)) (i j:Fin 3) (q:ℂ):
    (∫ z,(starRingEnd ℂ) (actualMagneticDirectional B (actualDiskFiniteMode B label (a i)) z q)*
      actualMagneticDirectional B (actualDiskFiniteMode B label (a j)) z q ∂actualDiskMeasure B)=
      inner ℂ (actualDiskMagneticLp B hB label (a i) (ha i) q)
        (actualDiskMagneticLp B hB label (a j) (ha j) q):=by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [actual_disk_magnetic_Lp_ae B hB label (a i) (ha i) q,
    actual_disk_magnetic_Lp_ae B hB label (a j) (ha j) q] with z hi hj
  rw [hi,hj,RCLike.inner_apply']

theorem actual_disk_basis_energy_inner (B:ℝ) (hB:0<B) (label:ι→ℤ) (a:Fin 3→ι→ℝ→ℂ)
    (ha:∀ j i,ActualDiskComplexCore (a j i)) (i j:Fin 3):
    actualDiskBasisEnergyGram B label a i j=
      inner ℂ (actualDiskMagneticLp B hB label (a i) (ha i) 1)
        (actualDiskMagneticLp B hB label (a j) (ha j) 1)+
      inner ℂ (actualDiskMagneticLp B hB label (a i) (ha i) Complex.I)
        (actualDiskMagneticLp B hB label (a j) (ha j) Complex.I):=by
  unfold actualDiskBasisEnergyGram actualMagneticCross
  rw [integral_add (actual_complex_cross_integrable
    (actual_disk_finite_magnetic_memLp B hB label (a i) (ha i) 1)
    (actual_disk_finite_magnetic_memLp B hB label (a j) (ha j) 1))
    (actual_complex_cross_integrable
    (actual_disk_finite_magnetic_memLp B hB label (a i) (ha i) Complex.I)
    (actual_disk_finite_magnetic_memLp B hB label (a j) (ha j) Complex.I))]
  rw [actual_disk_basis_magnetic_inner B hB label a ha i j 1,
    actual_disk_basis_magnetic_inner B hB label a ha i j Complex.I]

/-- Actual orthonormal disk L² spectral data, with magnetic components
and diagonal quadratic-form energies. Standard spectral and form-core
density data are explicitly external. A common finite signed Fourier
core approximation in graph norm is required for the three vectors. -/
structure ActualDiskSpectralGraphApprox (B:ℝ) (hB:0<B) (ell:ℝ) where
  mass:Fin 3→ActualDiskL2 B
  magX:Fin 3→ActualDiskL2 B
  magY:Fin 3→ActualDiskL2 B
  lam:Fin 3→ℝ
  nonneg:0≤ell
  lam_le:∀ i,lam i≤ell
  orthonormal:∀ i j,inner ℂ (mass i) (mass j)=actualDiagonalGram (fun _=>1) i j
  energy_diagonal:∀ i j,inner ℂ (magX i) (magX j)+inner ℂ (magY i) (magY j)=actualDiagonalGram lam i j
  count:ℕ→ℕ
  label:(n:ℕ)→Fin (count n)→ℤ
  profile:(n:ℕ)→Fin 3→Fin (count n)→ℝ→ℂ
  inj:∀ n,Function.Injective (label n)
  core:∀ n j i,ActualDiskComplexCore (profile n j i)
  mass_tendsto:∀ i,Tendsto (fun n=>actualDiskModeLp B hB (label n) (profile n i) (core n i)) atTop (𝓝 (mass i))
  magX_tendsto:∀ i,Tendsto (fun n=>actualDiskMagneticLp B hB (label n) (profile n i) (core n i) 1) atTop (𝓝 (magX i))
  magY_tendsto:∀ i,Tendsto (fun n=>actualDiskMagneticLp B hB (label n) (profile n i) (core n i) Complex.I) atTop (𝓝 (magY i))

theorem actual_disk_graph_mass_gram_tendsto (B:ℝ) (hB:0<B) (ell:ℝ)
    (A:ActualDiskSpectralGraphApprox B hB ell) (i j:Fin 3):
    Tendsto (fun n=>actualDiskBasisMassGram B (A.label n) (A.profile n) i j) atTop
      (𝓝 (actualDiagonalGram (fun _=>1) i j)):=by
  rw [←A.orthonormal]
  simp_rw [actual_disk_basis_mass_inner B hB _ _ (A.core _) i j]
  exact (A.mass_tendsto i).inner (A.mass_tendsto j)

theorem actual_disk_graph_energy_gram_tendsto (B:ℝ) (hB:0<B) (ell:ℝ)
    (A:ActualDiskSpectralGraphApprox B hB ell) (i j:Fin 3):
    Tendsto (fun n=>actualDiskBasisEnergyGram B (A.label n) (A.profile n) i j) atTop
      (𝓝 (actualDiagonalGram A.lam i j)):=by
  rw [←A.energy_diagonal]
  simp_rw [actual_disk_basis_energy_inner B hB _ _ (A.core _) i j]
  exact ((A.magX_tendsto i).inner (A.magX_tendsto j)).add
    ((A.magY_tendsto i).inner (A.magY_tendsto j))

theorem actual_disk_gram_approx_of_graph (B:ℝ) (hB:0<B) (ell:ℝ)
    (A:ActualDiskSpectralGraphApprox B hB ell):ActualDiskSpectralGramApprox B ell:=by
  refine ⟨A.nonneg,?_⟩
  intro ε hε
  have hm(i j:Fin 3):∀ᶠ n in atTop,‖actualDiskBasisMassGram B (A.label n) (A.profile n) i j-
      actualDiagonalGram (fun _=>1) i j‖≤ε:=by
    have h:=Metric.tendsto_atTop.mp (actual_disk_graph_mass_gram_tendsto B hB ell A i j) ε hε
    obtain ⟨n,hn⟩:=h
    filter_upwards [eventually_ge_atTop n] with k hk
    exact le_of_lt (by simpa only [dist_eq_norm] using hn k hk)
  have he(i j:Fin 3):∀ᶠ n in atTop,‖actualDiskBasisEnergyGram B (A.label n) (A.profile n) i j-
      actualDiagonalGram A.lam i j‖≤ε:=by
    have h:=Metric.tendsto_atTop.mp (actual_disk_graph_energy_gram_tendsto B hB ell A i j) ε hε
    obtain ⟨n,hn⟩:=h
    filter_upwards [eventually_ge_atTop n] with k hk
    exact le_of_lt (by simpa only [dist_eq_norm] using hn k hk)
  have hM:∀ᶠ n in atTop,∀ i j:Fin 3,‖actualDiskBasisMassGram B (A.label n) (A.profile n) i j-
      actualDiagonalGram (fun _=>1) i j‖≤ε:=by
    simp only [eventually_all]
    exact hm
  have hE:∀ᶠ n in atTop,∀ i j:Fin 3,‖actualDiskBasisEnergyGram B (A.label n) (A.profile n) i j-
      actualDiagonalGram A.lam i j‖≤ε:=by
    simp only [eventually_all]
    exact he
  obtain ⟨n,hnm,hne⟩:∃ n,(∀ i j:Fin 3,‖actualDiskBasisMassGram B (A.label n) (A.profile n) i j-
      actualDiagonalGram (fun _=>1) i j‖≤ε)∧(∀ i j:Fin 3,‖actualDiskBasisEnergyGram B (A.label n) (A.profile n) i j-
      actualDiagonalGram A.lam i j‖≤ε):=(hM.and hE).exists
  exact ⟨A.count n,A.label n,A.profile n,A.lam,A.inj n,A.core n,A.lam_le,hnm,hne⟩

theorem actual_disk_spectral_lower_of_graph (B:ℝ) (hB:0<B) (ell:ℝ)
    (A:ActualDiskSpectralGraphApprox B hB ell):3*B≤ell:=
  actual_disk_spectral_lower_of_gram_approx B hB ell (actual_disk_gram_approx_of_graph B hB ell A)

theorem actual_explicit_baur_counterexample_relative_graph (ellAnn ellDisk:ℝ)
    (hAnn:∀ γ:ℝ,ActualDirichletTrialUpper (6*Real.pi) γ→ellAnn≤γ)
    (A:ActualDiskSpectralGraphApprox (6*Real.pi) (by positivity) ellDisk):
    (volume:Measure ℂ).real (actualExplicitAnnulus (6*Real.pi))=1 ∧
    (volume:Measure ℂ).real (actualDiskDomain (6*Real.pi))=1 ∧ ellAnn<ellDisk:=
  actual_explicit_baur_counterexample_relative_gram_approx ellAnn ellDisk hAnn
    (actual_disk_gram_approx_of_graph _ (by positivity) _ A)

#print axioms BaurAnnulus.actual_disk_mode_Lp_ae
#print axioms BaurAnnulus.actual_disk_magnetic_Lp_ae
#print axioms BaurAnnulus.actual_disk_basis_mass_inner
#print axioms BaurAnnulus.actual_disk_basis_magnetic_inner
#print axioms BaurAnnulus.actual_disk_basis_energy_inner
#print axioms BaurAnnulus.actual_disk_graph_mass_gram_tendsto
#print axioms BaurAnnulus.actual_disk_graph_energy_gram_tendsto
#print axioms BaurAnnulus.actual_disk_gram_approx_of_graph
#print axioms BaurAnnulus.actual_disk_spectral_lower_of_graph
#print axioms BaurAnnulus.actual_explicit_baur_counterexample_relative_graph
end BaurAnnulus
