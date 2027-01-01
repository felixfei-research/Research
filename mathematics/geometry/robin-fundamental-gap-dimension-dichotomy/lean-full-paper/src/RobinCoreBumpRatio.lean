import RobinCoreBumpScaling
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal Interval
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1400000
theorem core_bump_combo_compact (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) (a b:ℝ):
    HasCompactSupport (coreBumpCombo K β hβ a b) := by
  apply (isCompact_Icc (a:=corePhysicalLeft K β hβ) (b:=corePhysicalRight K β hβ)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra h
  have H:=core_bump_combo_zero_near_outside K hβ a b x (fun h'=>h (Ioo_subset_Icc_self h'))
  exact hx (Filter.Eventually.self_of_nhds (p:=fun t=>coreBumpCombo K β hβ a b t=0) H)
theorem core_bump_integrals (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) (a b:ℝ) :
    (∫ x in Ioo (0:ℝ) 1,(coreBumpCombo K β hβ a b x)^2)=
      (alignedLocalizationRadius K β/4)*(∫ t in Ioo (0:ℝ) 1,(boundedTrialCombo a b t)^2) ∧
    (∫ x in Ioo (0:ℝ) 1,(deriv (coreBumpCombo K β hβ a b) x)^2)=
      (alignedLocalizationRadius K β/4)⁻¹*(∫ t in Ioo (0:ℝ) 1,(deriv (boundedTrialCombo a b) t)^2) := by
  let l:=corePhysicalLeft K β hβ
  let u:=corePhysicalRight K β hβ
  let L:=alignedLocalizationRadius K β/4
  let g:=coreBumpCombo K β hβ a b
  let f:=boundedTrialCombo a b
  have hL:0<L:=div_pos (aligned_localization_radius_pos K hβ) (by norm_num)
  have hU:u=l+L:=core_bump_length K hβ
  have hlu:l<u:=by linarith
  have hA:0<l:=by
    have H:=core_physical_interval_trim K hβ (show l∈Icc l u from ⟨le_rfl,hlu.le⟩)
    have hr:=aligned_localization_radius_pos K hβ
    linarith [H.1]
  have hB:u<1:=by
    have H:=core_physical_interval_trim K hβ (show u∈Icc l u from ⟨hlu.le,le_rfl⟩)
    have hr:=aligned_localization_radius_pos K hβ
    linarith [H.2]
  have hZ (x:ℝ) (hx:x∉Ioo l u):g x=0:=
    Filter.Eventually.self_of_nhds (p:=fun t=>g t=0) (core_bump_combo_zero_near_outside K hβ a b x hx)
  have hZD (x:ℝ) (hx:x∉Ioo l u):deriv g x=0 := by
    have H:HasDerivAt g 0 x:=(hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq (core_bump_combo_zero_near_outside K hβ a b x hx)
    exact H.deriv
  constructor
  · rw [set_integral_supported_interval (f:=fun x=>g x^2) hA hB hlu (fun x hx=>by change g x^2=0;rw [hZ x hx,zero_pow (by norm_num : (2:ℕ)≠0)]),
      ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hlu.le,hU]
    change (∫ x in l..l+L,(f ((x-l)/L))^2)=L*(∫ t in Ioo (0:ℝ) 1,f t^2)
    rw [interval_integral_rescale_real (fun t=>f t^2) hL,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  · rw [set_integral_supported_interval (f:=fun x=>(deriv g x)^2) hA hB hlu (fun x hx=>by change (deriv g x)^2=0;rw [hZD x hx,zero_pow (by norm_num : (2:ℕ)≠0)]),
      ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hlu.le,hU]
    change (∫ x in l..l+L,(deriv (coreBumpCombo K β hβ a b) x)^2)=_
    simp_rw [core_bump_derivative K hβ a b,mul_pow,intervalIntegral.integral_const_mul]
    change L⁻¹^2*(∫ x in l..l+L,(deriv f ((x-l)/L))^2)=L⁻¹*(∫ t in Ioo (0:ℝ) 1,(deriv f t)^2)
    rw [interval_integral_rescale_real (fun t=>(deriv f t)^2) hL,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    field_simp [hL.ne']
def coreBumpRatioConstant:ℝ:=16*boundedTrialDerivMax/boundedTrialMassMin
theorem core_bump_ratio_nonneg : 0≤coreBumpRatioConstant:=div_nonneg (mul_nonneg (by norm_num) bounded_trial_deriv_max_nonneg) bounded_trial_mass_min_pos.le
theorem core_bump_ratio (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) (a b:ℝ) :
    (∫ x in Ioo (0:ℝ) 1,(deriv (coreBumpCombo K β hβ a b) x)^2)≤
      coreBumpRatioConstant/(alignedLocalizationRadius K β)^2*(∫ x in Ioo (0:ℝ) 1,(coreBumpCombo K β hβ a b x)^2) := by
  let r:=alignedLocalizationRadius K β
  let L:=r/4
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have hL:0<L:=by dsimp [L];positivity
  have H:=core_bump_integrals K hβ a b
  rw [H.1,H.2]
  have hM:=bounded_trial_combo_mass_lower a b
  have hD:=bounded_trial_combo_deriv_upper a b
  have hC : boundedTrialDerivMax/boundedTrialMassMin*(∫ t in Ioo (0:ℝ) 1,(boundedTrialCombo a b t)^2)≥
      ∫ t in Ioo (0:ℝ) 1,(deriv (boundedTrialCombo a b) t)^2:=by
    apply hD.trans
    have hB:=mul_le_mul_of_nonneg_left hM (div_nonneg bounded_trial_deriv_max_nonneg bounded_trial_mass_min_pos.le)
    have he:boundedTrialDerivMax/boundedTrialMassMin*(boundedTrialMassMin*(a^2+b^2))=boundedTrialDerivMax*(a^2+b^2):=by field_simp [bounded_trial_mass_min_pos.ne']
    rw [he] at hB;exact hB
  change L⁻¹*(∫ t in Ioo (0:ℝ) 1,(deriv (boundedTrialCombo a b) t)^2)≤coreBumpRatioConstant/r^2*(L*(∫ t in Ioo (0:ℝ) 1,(boundedTrialCombo a b t)^2))
  apply (mul_le_mul_of_nonneg_left hC (inv_nonneg.mpr hL.le)).trans_eq
  unfold coreBumpRatioConstant
  dsimp [L]
  field_simp [hr.ne',bounded_trial_mass_min_pos.ne'];ring
#print axioms core_bump_combo_compact
#print axioms core_bump_integrals
#print axioms core_bump_ratio_nonneg
#print axioms core_bump_ratio
end RobinFull
