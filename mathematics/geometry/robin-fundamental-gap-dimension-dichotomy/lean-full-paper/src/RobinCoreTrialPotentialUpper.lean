import RobinCoreTrialMassReadout
import RobinDivergentFiberLower
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal Interval
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1300000
theorem core_trial_slice_mass_zero (K : DiameterAlignedBody) (β:ℝ) {g:ℝ→ℝ} {x:ℝ}
    (hx:g x=0) : coreTrialSliceMass K β g x=0 := by
  simp [coreTrialSliceMass,sliceMass,hx]
theorem physical_core_trial_slice_mass_integrable (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) {g:ℝ→ℝ}
    (hSupp:∀ x∉Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ),g x=0)
    (u:H1 (alignedRobinRegion K))
    (hu:(H1Mass (alignedRobinRegion K) u:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier] physicalCoreTrial K β hβ g) :
    IntegrableOn (coreTrialSliceMass K β g) (Ioo (0:ℝ) 1) := by
  let f:=physicalCoreTrial K β hβ g
  have hF:MemLp f 2 (BulkMeasure (alignedRobinRegion K).carrier):=MemLp.ae_eq hu (Lp.memLp _)
  have H:=aligned_slice_integrability K hF.integrable_sq
  apply H.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  unfold coreTrialSliceMass sliceMass
  rw [intervalIntegral.integral_of_le (aligned_width_positive K hx).le,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  change (physicalCoreTrial K β hβ g (planeCart x y))^2=(g x*sliceShiftMode (K.floor x) (K.roof x) β y)^2
  rw [physical_core_trial_value K hβ hSupp hx (Ioo_subset_Icc_self hy)]
theorem core_trial_potential_upper (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) {g:ℝ→ℝ}
    (hSupp:∀ x∉Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ),g x=0)
    (hM:IntegrableOn (coreTrialSliceMass K β g) (Ioo (0:ℝ) 1)) :
    (∫ x in Ioo (0:ℝ) 1,sliceUnitMu β (K.width x)*coreTrialSliceMass K β g x)≤
      (alignedThreshold K β+4/(alignedLocalizationRadius K β)^2)*
        (∫ x in Ioo (0:ℝ) 1,coreTrialSliceMass K β g x) := by
  let r:=alignedLocalizationRadius K β
  let ν:=alignedThreshold K β
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have hν:0<ν:=aligned_threshold_pos K hβ
  let m:=coreTrialSliceMass K β g
  have hm0 (x:ℝ) (hx:x∈Ioo (0:ℝ) 1):0≤m x:=
    (mul_nonneg (div_nonneg (sub_pos.mpr (aligned_width_positive K hx)).le (by norm_num)) (sq_nonneg _)).trans (core_trial_slice_mass_bounds K hβ hx).1
  have hP (x:ℝ) (hx:x∈Ioo (0:ℝ) 1):
      sliceUnitMu β (K.width x)*m x≤(ν+4/r^2)*m x := by
    by_cases hX:x∈Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)
    · let s:=(x-localizedCenter K β hβ)/r
      have H:=core_physical_rescale K hβ hX
      change |s| ≤1/8 ∧ localizedAxial K β hβ s=x at H
      have hC:=localized_core_spec K hβ (H.1.trans (by norm_num : (1/8:ℝ)≤1/4))
      unfold localizedPotential at hC
      rw [H.2] at hC
      have hPot:alignedPotential K β x≤4/r^2:=(le_div_iff₀ (sq_pos_of_pos hr)).mpr (by linarith only [hC.2])
      have hM':sliceUnitMu β (K.width x)≤ν+4/r^2:=by unfold alignedPotential at hPot;linarith
      exact mul_le_mul_of_nonneg_right hM' (hm0 x hx)
    · rw [show m x=0 from core_trial_slice_mass_zero K β (hSupp _ hX),mul_zero,mul_zero]
  have hH : IntegrableOn (fun x=>alignedFiberGround K β x*m x) (Ioo (0:ℝ) 1) := by
    apply (hM.const_mul (ν+4/r^2)).mono' ((aligned_fiber_ground_measurable K β).aestronglyMeasurable.mul hM.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change ‖alignedFiberGround K β x*m x‖≤_
    rw [aligned_ground_eq_mu K β hx,Real.norm_eq_abs]
    have hMu:0≤sliceUnitMu β (K.width x):=(slice_unit_mu_pos hβ (show 0<K.width x from sub_pos.mpr (aligned_width_positive K hx))).le
    rw [abs_of_nonneg (mul_nonneg hMu (hm0 x hx))]
    exact hP x hx
  have hI : IntegrableOn (fun x=>sliceUnitMu β (K.width x)*m x) (Ioo (0:ℝ) 1):=hH.congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx=>by change alignedFiberGround K β x*m x=sliceUnitMu β (K.width x)*m x;rw [aligned_ground_eq_mu K β hx])
  rw [←integral_const_mul]
  exact integral_mono_ae hI (hM.const_mul _) ((ae_restrict_mem measurableSet_Ioo).mono fun x hx=>hP x hx)
#print axioms core_trial_slice_mass_zero
#print axioms physical_core_trial_slice_mass_integrable
#print axioms core_trial_potential_upper
end RobinFull
