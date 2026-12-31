import BaurGeneralPlaneForm

/-! Arbitrary finite collection of distinctly labelled physical
annular cut modes. Their true finite complex sums have diagonal
actual magnetic and mass integrals, globally weak H¹ zero extension,
and strict Rayleigh bounds. -/
set_option maxHeartbeats 10000000
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators
namespace BaurAnnulus

structure ActualGenericRadialFamily (n:ℕ) (l u:ℝ) where
  seam:Fin n→ℝ
  profile:(i:Fin n)→ActualCompactRadialTrial l u (seam i)

variable {n:ℕ} {l u:ℝ}

def actualGenericFamilyMode (A:ActualGenericRadialFamily n l u) (i:Fin n):ℂ→ℂ:=
  actualGenericPlaneZero (A.profile i) i

def actualGenericCombination (A:ActualGenericRadialFamily n l u) (c:Fin n→ℂ) (z:ℂ):ℂ:=
  ∑ i,c i*actualGenericFamilyMode A i z

def actualGenericFamilyMass (A:ActualGenericRadialFamily n l u) (i:Fin n):ℝ:=
  ∫ z,‖actualGenericFamilyMode A i z‖^2 ∂actualGenericAnnularMeasure l u

def actualGenericFamilyEnergy (B:ℝ) (A:ActualGenericRadialFamily n l u) (i:Fin n):ℝ:=
  ∫ z,actualMagneticEnergyDensity B (actualGenericFamilyMode A i) z ∂actualGenericAnnularMeasure l u

theorem actual_generic_family_mass_cross (A:ActualGenericRadialFamily n l u) (hl:0<l) (i j:Fin n):
    (∫ z,(starRingEnd ℂ) (actualGenericFamilyMode A i z)*actualGenericFamilyMode A j z ∂actualGenericAnnularMeasure l u)=
      if i=j then (actualGenericFamilyMass A i:ℂ) else 0:=by
  by_cases h:i=j
  · subst j
    simp only [if_true,Complex.conj_mul',←Complex.ofReal_pow]
    rw [_root_.integral_complex_ofReal]
    rfl
  · rw [if_neg h]
    exact actual_generic_plane_mass_orthogonal (A.profile i) (A.profile j) hl i j (Fin.val_ne_of_ne h)

theorem actual_generic_family_energy_cross (B:ℝ) (A:ActualGenericRadialFamily n l u) (hl:0<l) (i j:Fin n):
    (∫ z,actualMagneticCross B (actualGenericFamilyMode A i) (actualGenericFamilyMode A j) z ∂actualGenericAnnularMeasure l u)=
      if i=j then (actualGenericFamilyEnergy B A i:ℂ) else 0:=by
  by_cases h:i=j
  · subst j
    simp only [if_true,actual_magnetic_self]
    rw [_root_.integral_complex_ofReal]
    rfl
  · rw [if_neg h]
    exact actual_generic_plane_magnetic_orthogonal (A.profile i) (A.profile j) hl B i j (Fin.val_ne_of_ne h)

theorem actual_generic_combination_memLp (A:ActualGenericRadialFamily n l u) (hl:0<l) (hlu:l≤u) (c:Fin n→ℂ):
    MemLp (actualGenericCombination A c) 2 (actualGenericAnnularMeasure l u):=
  memLp_finset_sum _ (fun i _=>(actual_generic_plane_memLp (A.profile i) hl hlu i).const_mul _)

theorem actual_generic_combination_mass_diagonal (A:ActualGenericRadialFamily n l u) (hl:0<l) (hlu:l≤u) (c:Fin n→ℂ):
    (∫ z,‖actualGenericCombination A c z‖^2 ∂actualGenericAnnularMeasure l u)=
      ∑ i,‖c i‖^2*actualGenericFamilyMass A i:=by
  have h:=actual_integral_weighted_cross_sum c (actualGenericFamilyMode A)
    (fun i=>actual_generic_plane_memLp (A.profile i) hl hlu i)
  simp_rw [actual_generic_family_mass_cross A hl] at h
  rw [actual_weighted_diagonal_sum] at h
  simp_rw [Complex.conj_mul',←Complex.ofReal_pow] at h
  change (∫ z,((‖actualGenericCombination A c z‖^2:ℝ):ℂ) ∂actualGenericAnnularMeasure l u)=_ at h
  rw [_root_.integral_complex_ofReal] at h
  exact_mod_cast h

theorem actual_generic_family_differentiable_ae (A:ActualGenericRadialFamily n l u) (hl:0<l) (hlu:l≤u):
    ∀ᶠ z in ae (volume:Measure ℂ),∀ i,DifferentiableAt ℝ (actualGenericFamilyMode A i) z:=by
  simp only [eventually_all]
  exact fun i=>actual_generic_plane_zero_ae_differentiable (A.profile i) hl hlu i

theorem actual_generic_combination_magnetic_linear (B:ℝ) (A:ActualGenericRadialFamily n l u) (c:Fin n→ℂ) (z q:ℂ)
    (hd:∀ i,DifferentiableAt ℝ (actualGenericFamilyMode A i) z):
    actualMagneticDirectional B (actualGenericCombination A c) z q=
      ∑ i,c i*actualMagneticDirectional B (actualGenericFamilyMode A i) z q:=by
  have hder:fderiv ℝ (actualGenericCombination A c) z=
      ∑ i,c i • fderiv ℝ (actualGenericFamilyMode A i) z:=by
    unfold actualGenericCombination
    rw [fderiv_fun_sum (fun (i:Fin n) _=>(hd i).const_mul (c i))]
    have hi(i:Fin n):fderiv ℝ (fun z=>c i*actualGenericFamilyMode A i z) z=
        c i • fderiv ℝ (actualGenericFamilyMode A i) z:=fderiv_const_mul (hd i) (c i)
    simp_rw [hi]
  unfold actualMagneticDirectional
  rw [hder,ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,actualGenericCombination,Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem actual_generic_combination_energy_diagonal (B:ℝ) (A:ActualGenericRadialFamily n l u)
    (hl:0<l) (hlu:l≤u) (c:Fin n→ℂ):
    (∫ z,actualMagneticEnergyDensity B (actualGenericCombination A c) z ∂actualGenericAnnularMeasure l u)=
      ∑ i,‖c i‖^2*actualGenericFamilyEnergy B A i:=by
  let μ:=actualGenericAnnularMeasure l u
  let f(i:Fin n)(z:ℂ):ℂ:=actualMagneticDirectional B (actualGenericFamilyMode A i) z 1
  let g(i:Fin n)(z:ℂ):ℂ:=actualMagneticDirectional B (actualGenericFamilyMode A i) z Complex.I
  have hf:∀ i,MemLp (f i) 2 μ:=fun i=>actual_generic_magnetic_memLp (A.profile i) hl hlu B i 1
  have hg:∀ i,MemLp (g i) 2 μ:=fun i=>actual_generic_magnetic_memLp (A.profile i) hl hlu B i Complex.I
  have hF:MemLp (fun z=>∑ i,c i*f i z) 2 μ:=memLp_finset_sum _ (fun i _=>(hf i).const_mul _)
  have hG:MemLp (fun z=>∑ i,c i*g i z) 2 μ:=memLp_finset_sum _ (fun i _=>(hg i).const_mul _)
  have hI1:=actual_complex_cross_integrable hF hF
  have hI2:=actual_complex_cross_integrable hG hG
  have hAE:∀ᶠ z in ae μ,∀ i,DifferentiableAt ℝ (actualGenericFamilyMode A i) z:=
    ae_mono Measure.restrict_le_self (actual_generic_family_differentiable_ae A hl hlu)
  have hEq:(fun z=>actualMagneticCross B (actualGenericCombination A c) (actualGenericCombination A c) z)=ᵐ[μ]
      (fun z=>(starRingEnd ℂ) (∑ i,c i*f i z)*(∑ j,c j*f j z)+
        (starRingEnd ℂ) (∑ i,c i*g i z)*(∑ j,c j*g j z)):=by
    filter_upwards [hAE] with z hz
    unfold actualMagneticCross
    rw [actual_generic_combination_magnetic_linear B A c z 1 hz,
      actual_generic_combination_magnetic_linear B A c z Complex.I hz]
  have hS:(∫ z,actualMagneticCross B (actualGenericCombination A c) (actualGenericCombination A c) z ∂μ)=
      ((∑ i,‖c i‖^2*actualGenericFamilyEnergy B A i:ℝ):ℂ):=by
    rw [integral_congr_ae hEq,integral_add hI1 hI2,
      actual_integral_weighted_cross_sum c f hf,actual_integral_weighted_cross_sum c g hg,
      ←Finset.sum_add_distrib]
    simp_rw [←Finset.sum_add_distrib,←mul_add,←integral_add
      (actual_complex_cross_integrable (hf _) (hf _)) (actual_complex_cross_integrable (hg _) (hg _))]
    change (∑ i,∑ j,((starRingEnd ℂ) (c i)*c j)*
      (∫ z,actualMagneticCross B (actualGenericFamilyMode A i) (actualGenericFamilyMode A j) z ∂μ))=_
    rw [←actual_weighted_diagonal_sum c (actualGenericFamilyEnergy B A)]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg (fun x:ℂ=>((starRingEnd ℂ) (c i)*c j)*x) (actual_generic_family_energy_cross B A hl i j)
  simp_rw [actual_magnetic_self] at hS
  rw [_root_.integral_complex_ofReal] at hS
  exact_mod_cast hS

theorem actual_generic_combination_lipschitz (A:ActualGenericRadialFamily n l u)
    (hl:0<l) (hlu:l≤u) (c:Fin n→ℂ):∃ K:ℝ≥0,LipschitzWith K (actualGenericCombination A c):=by
  classical
  have hS:∀ s:Finset (Fin n),∃ K:ℝ≥0,LipschitzWith K (fun z=>∑ i ∈ s,c i*actualGenericFamilyMode A i z):=by
    intro s
    induction s using Finset.induction_on with
    | empty=>exact ⟨0,by simpa using LipschitzWith.const (0:ℂ)⟩
    | @insert i s hi ih=>
      obtain ⟨K,hK⟩:=ih
      obtain ⟨J,hJ⟩:=actual_generic_plane_zero_lipschitz (A.profile i) hl hlu i
      have hJ':=actual_lipschitz_complex_const_mul (actualGenericFamilyMode A i) J hJ (c i)
      exact ⟨‖c i‖₊*J+K,by simpa only [Finset.sum_insert hi] using hJ'.add hK⟩
  exact hS Finset.univ

theorem actual_generic_combination_compact (A:ActualGenericRadialFamily n l u) (hlu:l≤u) (c:Fin n→ℂ):
    HasCompactSupport (actualGenericCombination A c):=by
  have hs:Function.support (actualGenericCombination A c)⊆Metric.closedBall 0 u:=by
    intro z hz
    by_contra hn
    have hR:¬‖z‖≤u:=by simpa using hn
    exact hz (by simp [actualGenericCombination,actualGenericFamilyMode,
      actual_generic_plane_zero_outside _ hlu _ z (fun h=>hR (show ‖z‖<u from h.2).le)])
  exact (isCompact_closedBall (0:ℂ) u).of_isClosed_subset isClosed_closure
    (closure_minimal hs (isCompact_closedBall (0:ℂ) u).isClosed)

theorem actual_generic_combination_weak_H1 (A:ActualGenericRadialFamily n l u)
    (hl:0<l) (hlu:l≤u) (c:Fin n→ℂ):
    ActualZeroExtensionWeakH1 (actualAnnulus l u) (actualGenericCombination A c):=by
  obtain ⟨K,hK⟩:=actual_generic_combination_lipschitz A hl hlu c
  have hc:=actual_generic_combination_compact A hlu c
  have hd:∀ᵐ z:ℂ ∂volume,DifferentiableAt ℝ (actualGenericCombination A c) z:=by
    filter_upwards [actual_generic_family_differentiable_ae A hl hlu] with z hz
    exact DifferentiableAt.fun_sum (fun i _=>(hz i).const_mul (c i))
  refine ⟨?_,hK.continuous.memLp_of_hasCompactSupport hc,actual_lipschitz_compact_fderiv_memLp _ K hK hc,
    actual_lipschitz_compact_projection_weak_IBP _ K hK hc hd⟩
  intro z hz
  simp [actualGenericCombination,actualGenericFamilyMode,actual_generic_plane_zero_outside _ hlu _ z hz]

theorem actual_generic_combination_mass_pos (A:ActualGenericRadialFamily n l u) (hl:0<l) (hlu:l≤u)
    (hPos:∀ i,0<actualGenericFamilyMass A i) (c:Fin n→ℂ) (hc:c≠0):
    0<∫ z,‖actualGenericCombination A c z‖^2 ∂actualGenericAnnularMeasure l u:=by
  rw [actual_generic_combination_mass_diagonal A hl hlu]
  obtain ⟨i,hi⟩:∃ i,c i≠0:=by by_contra! h; exact hc (funext h)
  exact (mul_pos (pow_pos (norm_pos_iff.mpr hi) 2) (hPos i)).trans_le
    (Finset.single_le_sum (fun j _=>mul_nonneg (sq_nonneg ‖c j‖) (hPos j).le) (Finset.mem_univ i))

theorem actual_generic_combination_rayleigh_strict (B:ℝ) (A:ActualGenericRadialFamily n l u)
    (hl:0<l) (hlu:l≤u) (γ:ℝ) (hBound:∀ i,actualGenericFamilyEnergy B A i<γ*actualGenericFamilyMass A i)
    (c:Fin n→ℂ) (hc:c≠0):
    (∫ z,actualMagneticEnergyDensity B (actualGenericCombination A c) z ∂actualGenericAnnularMeasure l u)<
      γ*(∫ z,‖actualGenericCombination A c z‖^2 ∂actualGenericAnnularMeasure l u):=by
  rw [actual_generic_combination_energy_diagonal B A hl hlu,actual_generic_combination_mass_diagonal A hl hlu,Finset.mul_sum]
  obtain ⟨i,hi⟩:∃ i,c i≠0:=by by_contra! h; exact hc (funext h)
  apply Finset.sum_lt_sum
  · intro j hj
    calc
      _≤‖c j‖^2*(γ*actualGenericFamilyMass A j):=mul_le_mul_of_nonneg_left (hBound j).le (sq_nonneg _)
      _=_:=by ring
  · exact ⟨i,Finset.mem_univ i,by
      calc
        _<‖c i‖^2*(γ*actualGenericFamilyMass A i):=mul_lt_mul_of_pos_left (hBound i) (pow_pos (norm_pos_iff.mpr hi) 2)
        _=_:=by ring⟩

#print axioms BaurAnnulus.actual_generic_family_mass_cross
#print axioms BaurAnnulus.actual_generic_family_energy_cross
#print axioms BaurAnnulus.actual_generic_combination_memLp
#print axioms BaurAnnulus.actual_generic_combination_mass_diagonal
#print axioms BaurAnnulus.actual_generic_family_differentiable_ae
#print axioms BaurAnnulus.actual_generic_combination_magnetic_linear
#print axioms BaurAnnulus.actual_generic_combination_energy_diagonal
#print axioms BaurAnnulus.actual_generic_combination_lipschitz
#print axioms BaurAnnulus.actual_generic_combination_compact
#print axioms BaurAnnulus.actual_generic_combination_weak_H1
#print axioms BaurAnnulus.actual_generic_combination_mass_pos
#print axioms BaurAnnulus.actual_generic_combination_rayleigh_strict
end BaurAnnulus
