import RobinCoreTrialPotentialUpper
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
theorem physical_core_trial_mass_lower (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β)
    (hLarge:8≤(alignedLocalizationRadius K β)^2*alignedThreshold K β)
    {g:ℝ→ℝ} (hg:Continuous g)
    (hSupp:∀ x∉Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ),g x=0)
    (u:H1 (alignedRobinRegion K))
    (hu:(H1Mass (alignedRobinRegion K) u:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier] physicalCoreTrial K β hβ g) :
    (alignedThickness K/8)*(∫ x in Ioo (0:ℝ) 1,(g x)^2)≤‖H1Mass (alignedRobinRegion K) u‖^2 := by
  let e:=alignedThickness K
  have he:0<e:=(aligned_thickness_spec K).2.1
  have hG:IntegrableOn (fun x=>g x^2) (Ioo (0:ℝ) 1):=(hg.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hM:=physical_core_trial_slice_mass_integrable K hβ hSupp u hu
  rw [physical_core_trial_mass K hβ hSupp u hu,←integral_const_mul]
  apply integral_mono_ae (hG.const_mul _) hM
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  by_cases hX:x∈Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)
  · have H:=(core_physical_width_bound K hβ hLarge hX).1
    change 1/2≤K.width x/e at H
    have H':e/2≤K.width x:=by linarith [(le_div_iff₀ he).mp H]
    have hL : e/8≤K.width x/4:=by linarith
    exact (mul_le_mul_of_nonneg_right hL (sq_nonneg _)).trans (core_trial_slice_mass_bounds K hβ hx).1
  · rw [hSupp x hX,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,core_trial_slice_mass_zero K β (hSupp x hX)]
#print axioms physical_core_trial_mass_lower
end RobinFull
