import BaurGeneralFinitePlaneSpan

/-! The genuine n-dimensional physical weak-H¹ annular trial
subspace and its strict eigenvalue upper bound, given only the
standard ordered orthonormal spectrum/form expansion. The first
n−1 spectral coordinates have a nonzero kernel on the n-plane,
so the variational min–max comparison is internal. -/
set_option maxHeartbeats 10000000
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators
namespace BaurAnnulus
local instance : Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩

abbrev ActualGenericAnnularL2 (l u:ℝ):=Lp ℂ 2 (actualGenericAnnularMeasure l u)
variable {n:ℕ} {l u:ℝ}

def actualGenericCombinationLp (A:ActualGenericRadialFamily n l u) (hl:0<l) (hlu:l≤u)
    (c:Fin n→ℂ):ActualGenericAnnularL2 l u:=
  (actual_generic_combination_memLp A hl hlu c).toLp _

theorem actual_generic_combination_Lp_ae (A:ActualGenericRadialFamily n l u) (hl:0<l) (hlu:l≤u) (c:Fin n→ℂ):
    (actualGenericCombinationLp A hl hlu c:ℂ→ℂ)=ᵐ[actualGenericAnnularMeasure l u] actualGenericCombination A c:=
  (actual_generic_combination_memLp A hl hlu c).coeFn_toLp

def actualGenericCombinationMap (A:ActualGenericRadialFamily n l u) (hl:0<l) (hlu:l≤u):
    (Fin n→ℂ) →ₗ[ℂ] ActualGenericAnnularL2 l u where
  toFun:=actualGenericCombinationLp A hl hlu
  map_add' c d:=by
    apply Lp.ext
    filter_upwards [actual_generic_combination_Lp_ae A hl hlu (c+d),actual_generic_combination_Lp_ae A hl hlu c,
      actual_generic_combination_Lp_ae A hl hlu d,Lp.coeFn_add (actualGenericCombinationLp A hl hlu c) (actualGenericCombinationLp A hl hlu d)]
      with z hcd hc hd hs
    rw [hcd,hs,Pi.add_apply,hc,hd]
    simp only [actualGenericCombination,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a c:=by
    apply Lp.ext
    filter_upwards [actual_generic_combination_Lp_ae A hl hlu (a • c),actual_generic_combination_Lp_ae A hl hlu c,
      Lp.coeFn_smul a (actualGenericCombinationLp A hl hlu c)] with z hac hc hsm
    change actualGenericCombinationLp A hl hlu (a • c) z=(a • actualGenericCombinationLp A hl hlu c) z
    rw [hac,hsm,Pi.smul_apply,hc]
    simp only [actualGenericCombination,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem actual_generic_combination_Lp_norm_sq (A:ActualGenericRadialFamily n l u) (hl:0<l) (hlu:l≤u)
    (c:Fin n→ℂ):‖actualGenericCombinationLp A hl hlu c‖^2=
      ∫ z,‖actualGenericCombination A c z‖^2 ∂actualGenericAnnularMeasure l u:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,←integral_re (L2.integrable_inner _ _)]
  simp only [inner_self_eq_norm_sq]
  apply integral_congr_ae
  filter_upwards [actual_generic_combination_Lp_ae A hl hlu c] with z hz
  rw [hz]

theorem actual_generic_combination_map_injective (A:ActualGenericRadialFamily n l u) (hl:0<l) (hlu:l≤u)
    (hPos:∀ i,0<actualGenericFamilyMass A i):Function.Injective (actualGenericCombinationMap A hl hlu):=by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  by_contra hn
  have h:=actual_generic_combination_mass_pos A hl hlu hPos c hn
  rw [←actual_generic_combination_Lp_norm_sq A hl hlu c] at h
  change actualGenericCombinationLp A hl hlu c=0 at hc
  rw [hc,norm_zero] at h
  norm_num at h

/-- Actual weak-Dirichlet physical n-plane with strict Rayleigh
ceiling for every nonzero vector, before spectral realization. -/
def ActualGenericStrictTrialUpper (B:ℝ) (n:ℕ) (l u γ:ℝ):Prop:=
  ∃ S:Submodule ℂ (ActualGenericAnnularL2 l u),Module.finrank ℂ S=n∧
    ∀ f∈S,f≠0→∃ U:ℂ→ℂ,ActualZeroExtensionWeakH1 (actualAnnulus l u) U∧
      U=ᵐ[actualGenericAnnularMeasure l u] (f:ℂ→ℂ)∧
      (∫ z,actualMagneticEnergyDensity B U z ∂actualGenericAnnularMeasure l u)<γ*‖f‖^2

theorem actual_generic_family_strict_trial (B:ℝ) (A:ActualGenericRadialFamily n l u)
    (hl:0<l) (hlu:l≤u) (γ:ℝ) (hPos:∀ i,0<actualGenericFamilyMass A i)
    (hBound:∀ i,actualGenericFamilyEnergy B A i<γ*actualGenericFamilyMass A i):
    ActualGenericStrictTrialUpper B n l u γ:=by
  let T:=actualGenericCombinationMap A hl hlu
  refine ⟨LinearMap.range T,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj (actual_generic_combination_map_injective A hl hlu hPos)]
    simp
  · rintro f ⟨c,hc⟩ hf
    have hne:c≠0:=by intro h; apply hf; rw [←hc,h,T.map_zero]
    refine ⟨actualGenericCombination A c,actual_generic_combination_weak_H1 A hl hlu c,?_,?_⟩
    · rw [←hc]
      exact (actual_generic_combination_Lp_ae A hl hlu c).symm
    · rw [←hc]
      change (∫ z,actualMagneticEnergyDensity B (actualGenericCombination A c) z ∂actualGenericAnnularMeasure l u)<
        γ*‖actualGenericCombinationLp A hl hlu c‖^2
      rw [actual_generic_combination_Lp_norm_sq A hl hlu]
      exact actual_generic_combination_rayleigh_strict B A hl hlu γ hBound c hne

def actualGenericSpectralCoeff (e:HilbertBasis ℕ ℂ (ActualGenericAnnularL2 l u))
    (f:ActualGenericAnnularL2 l u) (j:ℕ):ℂ:=inner ℂ (e j) f

theorem actual_generic_spectral_coeff_eq (e:HilbertBasis ℕ ℂ (ActualGenericAnnularL2 l u))
    (f:ActualGenericAnnularL2 l u) (j:ℕ):(e.repr f) j=actualGenericSpectralCoeff e f j:=
  HilbertBasis.repr_apply_apply _ _ _

theorem actual_generic_spectral_coeff_summable (e:HilbertBasis ℕ ℂ (ActualGenericAnnularL2 l u))
    (f:ActualGenericAnnularL2 l u):Summable (fun j:ℕ=>‖actualGenericSpectralCoeff e f j‖^2):=by
  have h:=(e.repr f).property.summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,actual_generic_spectral_coeff_eq] using h

theorem actual_generic_spectral_parseval (e:HilbertBasis ℕ ℂ (ActualGenericAnnularL2 l u))
    (f:ActualGenericAnnularL2 l u):(∑' j:ℕ,‖actualGenericSpectralCoeff e f j‖^2)=‖f‖^2:=by
  have h:=lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) (e.repr f)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,actual_generic_spectral_coeff_eq,LinearIsometryEquiv.norm_map] using h.symm

def actualGenericFirstCoords (e:HilbertBasis ℕ ℂ (ActualGenericAnnularL2 l u)) (k:ℕ):
    ActualGenericAnnularL2 l u →ₗ[ℂ] (Fin k→ℂ) where
  toFun f j:=actualGenericSpectralCoeff e f j
  map_add' f g:=by funext j; simp [actualGenericSpectralCoeff,inner_add_right]
  map_smul' a f:=by funext j; simp [actualGenericSpectralCoeff,inner_smul_right]

theorem actual_generic_n_plane_orthogonal (e:HilbertBasis ℕ ℂ (ActualGenericAnnularL2 l u))
    (S:Submodule ℂ (ActualGenericAnnularL2 l u)) (hS:Module.finrank ℂ S=n) (hn:0<n):
    ∃ f∈S,f≠0∧∀ j<n-1,actualGenericSpectralCoeff e f j=0:=by
  let P:S→ₗ[ℂ] (Fin (n-1)→ℂ):=(actualGenericFirstCoords e (n-1)).comp S.subtype
  by_contra h
  have hi:Function.Injective P:=by
    apply (injective_iff_map_eq_zero P).mpr
    intro v hv
    by_contra hn'
    have hne:(v:ActualGenericAnnularL2 l u)≠0:=fun he=>hn' (Subtype.ext he)
    refine h ⟨(v:ActualGenericAnnularL2 l u),v.property,hne,?_⟩
    intro j hj
    exact congrFun hv ⟨j,hj⟩
  have hr:=LinearMap.finrank_range_of_inj hi
  have hh:=Submodule.finrank_le (LinearMap.range P)
  have hdim:Module.finrank ℂ (Fin (n-1)→ℂ)=n-1:=by simp
  rw [hr,hS,hdim] at hh
  omega

/-- Standard physical annular spectral form realization for arbitrary
positive radii. The exact eigenvalue comparison is not assumed. -/
structure ActualGenericAnnularSpectralForm (B l u:ℝ) where
  basis:HilbertBasis ℕ ℂ (ActualGenericAnnularL2 l u)
  lam:ℕ→ℝ
  mono:Monotone lam
  form_expansion:∀ (f:ActualGenericAnnularL2 l u) (U:ℂ→ℂ),
    ActualZeroExtensionWeakH1 (actualAnnulus l u) U→
    U=ᵐ[actualGenericAnnularMeasure l u] (f:ℂ→ℂ)→
    Summable (fun j=>lam j*‖actualGenericSpectralCoeff basis f j‖^2) ∧
    (∫ z,actualMagneticEnergyDensity B U z ∂actualGenericAnnularMeasure l u)=
      ∑' j,lam j*‖actualGenericSpectralCoeff basis f j‖^2

theorem actual_generic_spectral_lower_on_kernel (B:ℝ) (A:ActualGenericAnnularSpectralForm B l u)
    (k:ℕ) (f:ActualGenericAnnularL2 l u) (U:ℂ→ℂ)
    (hU:ActualZeroExtensionWeakH1 (actualAnnulus l u) U)
    (hf:U=ᵐ[actualGenericAnnularMeasure l u] (f:ℂ→ℂ))
    (hOrth:∀ j<k,actualGenericSpectralCoeff A.basis f j=0):
    A.lam k*‖f‖^2≤∫ z,actualMagneticEnergyDensity B U z ∂actualGenericAnnularMeasure l u:=by
  obtain ⟨hs,hE⟩:=A.form_expansion f U hU hf
  have hp:=actual_generic_spectral_coeff_summable A.basis f
  rw [hE,←actual_generic_spectral_parseval A.basis f,←tsum_mul_left]
  apply Summable.tsum_le_tsum _ (hp.mul_left _) hs
  intro j
  by_cases hj:k≤j
  · exact mul_le_mul_of_nonneg_right (A.mono hj) (sq_nonneg _)
  · simp [hOrth j (lt_of_not_ge hj)]

theorem actual_generic_spectral_upper_from_trial (B:ℝ) (A:ActualGenericAnnularSpectralForm B l u)
    (hn:0<n) (γ:ℝ) (hTrial:ActualGenericStrictTrialUpper B n l u γ):A.lam (n-1)<γ:=by
  obtain ⟨S,hS,hTrial⟩:=hTrial
  obtain ⟨f,hf,hne,hOrth⟩:=actual_generic_n_plane_orthogonal A.basis S hS hn
  obtain ⟨U,hU,hAe,hE⟩:=hTrial f hf hne
  have hlo:=actual_generic_spectral_lower_on_kernel B A (n-1) f U hU hAe hOrth
  exact lt_of_mul_lt_mul_right (hlo.trans_lt hE) (sq_nonneg _)

#print axioms BaurAnnulus.actual_generic_combination_Lp_ae
#print axioms BaurAnnulus.actual_generic_combination_Lp_norm_sq
#print axioms BaurAnnulus.actual_generic_combination_map_injective
#print axioms BaurAnnulus.actual_generic_family_strict_trial
#print axioms BaurAnnulus.actual_generic_spectral_coeff_eq
#print axioms BaurAnnulus.actual_generic_spectral_coeff_summable
#print axioms BaurAnnulus.actual_generic_spectral_parseval
#print axioms BaurAnnulus.actual_generic_n_plane_orthogonal
#print axioms BaurAnnulus.actual_generic_spectral_lower_on_kernel
#print axioms BaurAnnulus.actual_generic_spectral_upper_from_trial
end BaurAnnulus
