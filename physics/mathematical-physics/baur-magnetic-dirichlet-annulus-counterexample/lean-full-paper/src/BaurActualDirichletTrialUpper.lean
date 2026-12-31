import BaurActualWeakZeroExtension

/-! Actual global weak H¹ zero extensions for every member of the
three-dimensional physical L² trial subspace, with one uniform strict
magnetic Rayleigh ceiling below 3B. The classical smooth-annulus
zero-extension characterization and Rayleigh–Ritz spectral theorem
are explicitly separated as the standard analytic link to eigenvalues. -/
set_option maxHeartbeats 8000000
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate
namespace BaurAnnulus

def actualThreeZeroMode (B:ℝ) (c:Fin 3→ℂ) (z:ℂ):ℂ:=
  ∑ i,c i*actualPlaneZeroExtension B i z

theorem actual_lipschitz_complex_const_mul (f:ℂ→ℂ) (K:ℝ≥0) (hf:LipschitzWith K f) (c:ℂ):
    LipschitzWith (‖c‖₊*K) (fun z=>c*f z):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,←mul_sub,norm_mul,dist_eq_norm]
  change ‖c‖*‖f x-f y‖≤_
  exact le_trans (mul_le_mul_of_nonneg_left (hf.norm_sub_le x y) (norm_nonneg c))
    (by simp [mul_assoc])

theorem actual_three_zero_mode_lipschitz (B:ℝ) (hB:0<B) (c:Fin 3→ℂ):
    ∃ K:ℝ≥0,LipschitzWith K (actualThreeZeroMode B c):=by
  obtain ⟨K₀,h₀⟩:=actual_plane_zero_extension_lipschitz B hB 0
  obtain ⟨K₁,h₁⟩:=actual_plane_zero_extension_lipschitz B hB 1
  obtain ⟨K₂,h₂⟩:=actual_plane_zero_extension_lipschitz B hB 2
  have h₀':=actual_lipschitz_complex_const_mul _ _ h₀ (c 0)
  have h₁':=actual_lipschitz_complex_const_mul _ _ h₁ (c 1)
  have h₂':=actual_lipschitz_complex_const_mul _ _ h₂ (c 2)
  refine ⟨(‖c 0‖₊*K₀+‖c 1‖₊*K₁)+‖c 2‖₊*K₂,?_⟩
  change LipschitzWith _ (fun z=>∑ i:Fin 3,c i*actualPlaneZeroExtension B i z)
  simp only [Fin.sum_univ_three]
  exact (h₀'.add h₁').add h₂'

theorem actual_three_zero_mode_outside (B:ℝ) (hB:0<B) (c:Fin 3→ℂ) (z:ℂ)
    (hz:z∉actualExplicitAnnulus B):actualThreeZeroMode B c z=0:=by
  simp [actualThreeZeroMode,actual_plane_zero_extension_outside B hB _ z hz]

theorem actual_three_zero_mode_inside (B:ℝ) (hB:0<B) (c:Fin 3→ℂ) (z:ℂ)
    (hz:z∈actualExplicitAnnulus B):actualThreeZeroMode B c z=actualThreeMode B c z:=by
  simp [actualThreeZeroMode,actualThreeMode,actual_plane_zero_extension_inside B hB _ z hz]

theorem actual_three_zero_mode_compact_support (B:ℝ) (hB:0<B) (c:Fin 3→ℂ):
    HasCompactSupport (actualThreeZeroMode B c):=by
  have hs:Function.support (actualThreeZeroMode B c)⊆Metric.closedBall 0 (actualRadius B b):=by
    intro z hz
    by_contra hn
    have hR:¬‖z‖≤actualRadius B b:=by simpa using hn
    have hn':z∉actualExplicitAnnulus B:=fun h=>hR (show ‖z‖<actualRadius B b from h.2).le
    exact hz (actual_three_zero_mode_outside B hB c z hn')
  have hc:=isCompact_closedBall (0:ℂ) (actualRadius B b)
  exact hc.of_isClosed_subset isClosed_closure (closure_minimal hs hc.isClosed)

theorem actual_three_zero_mode_differentiable_ae (B:ℝ) (hB:0<B) (c:Fin 3→ℂ):
    ∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ (actualThreeZeroMode B c) z:=by
  filter_upwards [actual_plane_zero_extension_differentiable_ae B hB 0,
    actual_plane_zero_extension_differentiable_ae B hB 1,
    actual_plane_zero_extension_differentiable_ae B hB 2] with z h₀ h₁ h₂
  change DifferentiableAt ℝ (fun z=>∑ i:Fin 3,c i*actualPlaneZeroExtension B i z) z
  simp only [Fin.sum_univ_three]
  exact ((h₀.const_mul (c 0)).add (h₁.const_mul (c 1))).add (h₂.const_mul (c 2))

theorem actual_three_zero_mode_weak_H1 (B:ℝ) (hB:0<B) (c:Fin 3→ℂ):
    ActualZeroExtensionWeakH1 (actualExplicitAnnulus B) (actualThreeZeroMode B c):=by
  obtain ⟨K,hK⟩:=actual_three_zero_mode_lipschitz B hB c
  have hc:=actual_three_zero_mode_compact_support B hB c
  have hd:=actual_three_zero_mode_differentiable_ae B hB c
  exact ⟨actual_three_zero_mode_outside B hB c,hK.continuous.memLp_of_hasCompactSupport hc,
    actual_lipschitz_compact_fderiv_memLp _ K hK hc,
    actual_lipschitz_compact_projection_weak_IBP _ K hK hc hd⟩

theorem actual_three_zero_mode_energy_inside (B:ℝ) (hB:0<B) (c:Fin 3→ℂ) (z:ℂ)
    (hz:z∈actualExplicitAnnulus B):
    actualMagneticEnergyDensity B (actualThreeZeroMode B c) z=
      actualMagneticEnergyDensity B (actualThreeMode B c) z:=by
  have he:actualThreeZeroMode B c=ᶠ[𝓝 z] actualThreeMode B c:=by
    filter_upwards [(actual_explicit_annulus_open B).mem_nhds hz] with w hw
    exact actual_three_zero_mode_inside B hB c w hw
  have hd:=he.fderiv_eq (𝕜:=ℝ)
  unfold actualMagneticEnergyDensity actualMagneticDirectional
  rw [hd,actual_three_zero_mode_inside B hB c z hz]

def actualModeRayleigh (B:ℝ) (m:Fin 3):ℝ:=actualModeEnergy B m/actualModeMass B m
def actualTrialRayleighCeiling (B:ℝ):ℝ:=
  max (max (actualModeRayleigh B 0) (actualModeRayleigh B 1)) (actualModeRayleigh B 2)

theorem actual_mode_rayleigh_lt (B:ℝ) (hB:0<B) (m:Fin 3):
    actualModeRayleigh B m <3*B:=by
  unfold actualModeRayleigh
  exact (div_lt_iff₀ (actual_mode_mass_pos B hB m)).mpr (actual_mode_energy_lt B hB m)

theorem actual_trial_rayleigh_ceiling_lt (B:ℝ) (hB:0<B):
    actualTrialRayleighCeiling B<3*B:=by
  unfold actualTrialRayleighCeiling
  exact max_lt (max_lt (actual_mode_rayleigh_lt B hB 0) (actual_mode_rayleigh_lt B hB 1))
    (actual_mode_rayleigh_lt B hB 2)

theorem actual_mode_rayleigh_ceiling_le (B:ℝ) (m:Fin 3):
    actualModeRayleigh B m≤actualTrialRayleighCeiling B:=by
  unfold actualTrialRayleighCeiling
  fin_cases m
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _

theorem actual_three_mode_uniform_ceiling (B:ℝ) (hB:0<B) (c:Fin 3→ℂ):
    (∫ z,actualMagneticEnergyDensity B (actualThreeZeroMode B c) z ∂actualExplicitMeasure B)
      ≤actualTrialRayleighCeiling B*‖actualThreeModeLp B hB c‖^2:=by
  have he:(∫ z,actualMagneticEnergyDensity B (actualThreeZeroMode B c) z ∂actualExplicitMeasure B)=
      ∫ z,actualMagneticEnergyDensity B (actualThreeMode B c) z ∂actualExplicitMeasure B:=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (actual_explicit_annulus_measurable B)] with z hz
    exact actual_three_zero_mode_energy_inside B hB c z hz
  rw [he,actual_three_mode_energy_diagonal B hB,actual_trial_Lp_norm_sq,
    actual_three_mode_mass_diagonal B hB,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  have h:=actual_mode_rayleigh_ceiling_le B m
  unfold actualModeRayleigh at h
  have hE:actualModeEnergy B m≤actualTrialRayleighCeiling B*actualModeMass B m:=
    (div_le_iff₀ (actual_mode_mass_pos B hB m)).mp h
  calc
    _≤‖c m‖^2*(actualTrialRayleighCeiling B*actualModeMass B m):=
      mul_le_mul_of_nonneg_left hE (sq_nonneg _)
    _=_:=by ring

/-- Actual dimension-three trial data in the physical Hilbert space,
with literal global weak H¹ zero extension and one common Rayleigh
ceiling. This does not posit an eigenvalue or operator realization. -/
def ActualDirichletTrialUpper (B γ:ℝ):Prop:=
  ∃ S:Submodule ℂ (Lp ℂ 2 (actualExplicitMeasure B)),Module.finrank ℂ S=3 ∧
    ∀ f∈S,∃ U:ℂ→ℂ,
      ActualZeroExtensionWeakH1 (actualExplicitAnnulus B) U ∧
      U=ᵐ[actualExplicitMeasure B] (f:ℂ→ℂ) ∧
      (∫ z,actualMagneticEnergyDensity B U z ∂actualExplicitMeasure B)≤γ*‖f‖^2

theorem actual_explicit_annulus_dirichlet_trial_upper (B:ℝ) (hB:0<B):
    ActualDirichletTrialUpper B (actualTrialRayleighCeiling B):=by
  refine ⟨actualTrialSubspace B hB,actual_trial_subspace_finrank B hB,?_⟩
  intro f hf
  obtain ⟨c,hc⟩:=hf
  change actualThreeModeLp B hB c=f at hc
  refine ⟨actualThreeZeroMode B c,actual_three_zero_mode_weak_H1 B hB c,?_,?_⟩
  · rw [←hc]
    filter_upwards [ae_restrict_mem (actual_explicit_annulus_measurable B),
      actual_three_mode_Lp_ae B hB c] with z hz hr
    rw [actual_three_zero_mode_inside B hB c z hz,hr]
  · rw [←hc]
    exact actual_three_mode_uniform_ceiling B hB c

theorem actual_explicit_annulus_strict_dirichlet_trial_upper (B:ℝ) (hB:0<B):
    ∃ γ:ℝ,γ<3*B ∧ ActualDirichletTrialUpper B γ:=
  ⟨actualTrialRayleighCeiling B,actual_trial_rayleigh_ceiling_lt B hB,
    actual_explicit_annulus_dirichlet_trial_upper B hB⟩

/-- Spectral upper half of the explicit counterexample, conditional
only on the classical weak-zero-extension and Rayleigh–Ritz link for
the annulus: any actual dimension-three admissible trial ceiling is
an upper bound for ell3. The disk comparator is independent. -/
theorem actual_explicit_annulus_spectral_upper (B:ℝ) (hB:0<B) (ell3:ℝ)
    (hMinMax:∀ γ:ℝ,ActualDirichletTrialUpper B γ→ell3≤γ):
    ell3<3*B:=
  (hMinMax _ (actual_explicit_annulus_dirichlet_trial_upper B hB)).trans_lt
    (actual_trial_rayleigh_ceiling_lt B hB)

#print axioms BaurAnnulus.actual_lipschitz_complex_const_mul
#print axioms BaurAnnulus.actual_three_zero_mode_lipschitz
#print axioms BaurAnnulus.actual_three_zero_mode_outside
#print axioms BaurAnnulus.actual_three_zero_mode_inside
#print axioms BaurAnnulus.actual_three_zero_mode_compact_support
#print axioms BaurAnnulus.actual_three_zero_mode_differentiable_ae
#print axioms BaurAnnulus.actual_three_zero_mode_weak_H1
#print axioms BaurAnnulus.actual_three_zero_mode_energy_inside
#print axioms BaurAnnulus.actual_mode_rayleigh_lt
#print axioms BaurAnnulus.actual_trial_rayleigh_ceiling_lt
#print axioms BaurAnnulus.actual_mode_rayleigh_ceiling_le
#print axioms BaurAnnulus.actual_three_mode_uniform_ceiling
#print axioms BaurAnnulus.actual_explicit_annulus_dirichlet_trial_upper
#print axioms BaurAnnulus.actual_explicit_annulus_strict_dirichlet_trial_upper
#print axioms BaurAnnulus.actual_explicit_annulus_spectral_upper
end BaurAnnulus
