import BaurActualThreeModeSpan

/-! The explicit trial span as a genuine three-dimensional complex
subspace of the actual annular L² space, and the physical unit-area
identity at B=6π. The Dirichlet form-domain bridge remains separate. -/
set_option maxHeartbeats 6000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped ENNReal ComplexConjugate BigOperators
namespace BaurAnnulus

theorem actual_three_mode_memLp (B:ℝ) (hB:0<B) (c:Fin 3→ℂ):
    MemLp (actualThreeMode B c) 2 (actualExplicitMeasure B):=by
  unfold actualThreeMode
  exact memLp_finset_sum _ (fun i _=>(actual_explicit_mode_memLp B hB i).const_mul (c i))

def actualThreeModeLp (B:ℝ) (hB:0<B) (c:Fin 3→ℂ):
    Lp ℂ 2 (actualExplicitMeasure B):=
  (actual_three_mode_memLp B hB c).toLp (actualThreeMode B c)

theorem actual_three_mode_Lp_ae (B:ℝ) (hB:0<B) (c:Fin 3→ℂ):
    (actualThreeModeLp B hB c:ℂ→ℂ)=ᵐ[actualExplicitMeasure B] actualThreeMode B c:=
  (actual_three_mode_memLp B hB c).coeFn_toLp

def actualTrialLinearMap (B:ℝ) (hB:0<B):
    (Fin 3→ℂ) →ₗ[ℂ] Lp ℂ 2 (actualExplicitMeasure B) where
  toFun:=actualThreeModeLp B hB
  map_add' c d:=by
    apply Lp.ext
    filter_upwards [actual_three_mode_Lp_ae B hB (c+d),actual_three_mode_Lp_ae B hB c,
      actual_three_mode_Lp_ae B hB d,Lp.coeFn_add (actualThreeModeLp B hB c) (actualThreeModeLp B hB d)] with z hcd hc hd hsum
    rw [hcd,hsum,Pi.add_apply,hc,hd]
    simp only [actualThreeMode,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a c:=by
    apply Lp.ext
    filter_upwards [actual_three_mode_Lp_ae B hB (a • c),actual_three_mode_Lp_ae B hB c,
      Lp.coeFn_smul a (actualThreeModeLp B hB c)] with z hac hc hsm
    change actualThreeModeLp B hB (a • c) z = (a • actualThreeModeLp B hB c) z
    rw [hac,hsm,Pi.smul_apply,hc]
    simp only [actualThreeMode,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem actual_trial_linear_map_injective (B:ℝ) (hB:0<B):
    Function.Injective (actualTrialLinearMap B hB):=by
  apply (injective_iff_map_eq_zero (actualTrialLinearMap B hB)).mpr
  intro c hc
  by_contra hn
  have hzero:actualThreeMode B c=ᵐ[actualExplicitMeasure B] (0:ℂ→ℂ):=by
    have hc':actualThreeModeLp B hB c=0:=hc
    have hf:=actual_three_mode_Lp_ae B hB c
    rw [hc'] at hf
    exact hf.symm.trans (Lp.coeFn_zero ℂ 2 (actualExplicitMeasure B))
  have hI:(∫ z,‖actualThreeMode B c z‖^2 ∂actualExplicitMeasure B)=0:=by
    calc
      _ = ∫ z,(0:ℝ) ∂actualExplicitMeasure B:=by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [hzero] with z hz
        simp [hz]
      _=0:=integral_zero _ _
  exact (actual_three_mode_nonzero_mass B hB c hn).ne' hI

def actualTrialSubspace (B:ℝ) (hB:0<B):Submodule ℂ (Lp ℂ 2 (actualExplicitMeasure B)):=
  LinearMap.range (actualTrialLinearMap B hB)

theorem actual_trial_subspace_finrank (B:ℝ) (hB:0<B):
    Module.finrank ℂ (actualTrialSubspace B hB)=3:=by
  unfold actualTrialSubspace
  rw [LinearMap.finrank_range_of_inj (actual_trial_linear_map_injective B hB)]
  simp

theorem actual_trial_Lp_norm_sq (B:ℝ) (hB:0<B) (c:Fin 3→ℂ):
    ‖actualThreeModeLp B hB c‖^2=∫ z,‖actualThreeMode B c z‖^2 ∂actualExplicitMeasure B:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,←integral_re (L2.integrable_inner _ _)]
  simp only [inner_self_eq_norm_sq]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [actual_three_mode_Lp_ae B hB c] with z hz
  rw [hz]

theorem actual_trial_subspace_rayleigh (B:ℝ) (hB:0<B)
    (f:Lp ℂ 2 (actualExplicitMeasure B)) (hf:f∈actualTrialSubspace B hB) (hn:f≠0):
    ∃ c:Fin 3→ℂ,
      actualThreeModeLp B hB c=f ∧
      (∫ z,actualMagneticEnergyDensity B (actualThreeMode B c) z ∂actualExplicitMeasure B)
        < 3*B*‖f‖^2:=by
  obtain ⟨c,hc⟩:=hf
  change actualThreeModeLp B hB c=f at hc
  refine ⟨c,hc,?_⟩
  have hn':c≠0:=by
    intro h0
    have hmap:(actualTrialLinearMap B hB) c=f:=hc
    rw [h0,map_zero] at hmap
    exact hn hmap.symm
  rw [←hc,actual_trial_Lp_norm_sq]
  exact actual_three_mode_rayleigh_strict B hB c hn'

theorem actual_explicit_annulus_area (B:ℝ) (hB:0<B):
    (volume:Measure ℂ).real (actualExplicitAnnulus B)=6*Real.pi/B:=by
  let ra:=actualRadius B a
  let rb:=actualRadius B b
  have ha:0<ra:=actual_radius_positive B a hB a_pos
  have hab:ra≤rb:=actual_radius_monotone B hB (by linarith [a_lt_one,b_bounds.1])
  have h:=actual_plane_norm_real ra rb ha.le 0 (fun _=>1)
  have hconst:(fun z:ℂ=>‖actualPlaneMode 0 (fun _=>((1:ℝ):ℂ)) z‖^2)=(fun _=>(1:ℝ)):=by
    funext z
    simp [actualPlaneMode,actualAngularPhase]
  simp only [Nat.cast_zero] at h
  rw [hconst] at h
  simp only [one_pow,one_mul,MeasureTheory.integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ] at h
  change (volume:Measure ℂ).real (actualAnnulus ra rb)=_ at h
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hab,integral_id] at h
  change (volume:Measure ℂ).real (actualAnnulus ra rb)=_
  rw [h]
  have hap:=a_pos
  have hbp:0<b:=by linarith [b_bounds.1]
  have hra2:ra^2=2*a/B:=by unfold ra actualRadius; rw [Real.sq_sqrt (by positivity)]
  have hrb2:rb^2=2*b/B:=by unfold rb actualRadius; rw [Real.sq_sqrt (by positivity)]
  rw [hra2,hrb2]
  unfold b
  field_simp
  ring

theorem actual_explicit_annulus_unit_area:
    (volume:Measure ℂ).real (actualExplicitAnnulus (6*Real.pi))=1:=by
  rw [actual_explicit_annulus_area _ (by positivity)]
  exact div_self (by positivity)

#print axioms BaurAnnulus.actual_three_mode_memLp
#print axioms BaurAnnulus.actual_three_mode_Lp_ae
#print axioms BaurAnnulus.actual_trial_linear_map_injective
#print axioms BaurAnnulus.actual_trial_subspace_finrank
#print axioms BaurAnnulus.actual_trial_Lp_norm_sq
#print axioms BaurAnnulus.actual_trial_subspace_rayleigh
#print axioms BaurAnnulus.actual_explicit_annulus_area
#print axioms BaurAnnulus.actual_explicit_annulus_unit_area
end BaurAnnulus
