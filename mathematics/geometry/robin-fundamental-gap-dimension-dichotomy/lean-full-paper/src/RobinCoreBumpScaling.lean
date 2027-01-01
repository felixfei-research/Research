import RobinCorePhysicalWidth
import RobinBoundedTrialRatio
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1300000
def coreBumpArg (K : DiameterAlignedBody) (β:ℝ) (hβ:0<β) (x:ℝ):=
  (x-corePhysicalLeft K β hβ)/(alignedLocalizationRadius K β/4)
def coreBumpCombo (K : DiameterAlignedBody) (β:ℝ) (hβ:0<β) (a b:ℝ) (x:ℝ):=
  boundedTrialCombo a b (coreBumpArg K β hβ x)
theorem core_bump_length (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) :
    corePhysicalRight K β hβ=corePhysicalLeft K β hβ+alignedLocalizationRadius K β/4:=by
  unfold corePhysicalRight corePhysicalLeft localizedAxial;ring
theorem core_bump_arg_inside_iff (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) {x:ℝ} :
    coreBumpArg K β hβ x∈Ioo (0:ℝ) 1↔x∈Ioo (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ) := by
  have hr:0<alignedLocalizationRadius K β/4:=div_pos (aligned_localization_radius_pos K hβ) (by norm_num)
  unfold coreBumpArg
  rw [core_bump_length K hβ]
  constructor
  · intro hx
    exact ⟨by linarith [(lt_div_iff₀ hr).mp hx.1],by linarith [(div_lt_iff₀ hr).mp hx.2]⟩
  · intro hx
    exact ⟨(lt_div_iff₀ hr).mpr (by linarith [hx.1]),(div_lt_iff₀ hr).mpr (by linarith [hx.2])⟩
theorem core_bump_combo_smooth (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) (a b:ℝ) :
    ContDiff ℝ 1 (coreBumpCombo K β hβ a b) := by
  exact (bounded_trial_combo_smooth a b).comp ((contDiff_id.sub contDiff_const).div_const _)
theorem core_bump_combo_zero_near_outside (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) (a b:ℝ)
    (x:ℝ) (hx:x∉Ioo (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)) :
    ∀ᶠ t in 𝓝 x,coreBumpCombo K β hβ a b t=0 := by
  have hX:coreBumpArg K β hβ x∉Icc (1/4:ℝ) (3/4):=fun h=>hx ((core_bump_arg_inside_iff K hβ).mp
    ⟨by linarith [h.1],by linarith [h.2]⟩)
  have hC:Continuous (coreBumpArg K β hβ):=(continuous_id.sub continuous_const).div_const _
  have hN:∀ᶠ t in 𝓝 x,coreBumpArg K β hβ t∈(Icc (1/4:ℝ) (3/4))ᶜ:=
    hC.continuousAt (isClosed_Icc.isOpen_compl.mem_nhds hX)
  exact hN.mono fun t ht=>bounded_trial_combo_support a b _ ht
theorem core_bump_derivative (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) (a b x:ℝ) :
    deriv (coreBumpCombo K β hβ a b) x=
      ((alignedLocalizationRadius K β/4)⁻¹)*deriv (boundedTrialCombo a b) (coreBumpArg K β hβ x) := by
  let L:=alignedLocalizationRadius K β/4
  have hD:=((hasDerivAt_id x).sub_const (corePhysicalLeft K β hβ)).div_const L
  have H:=((bounded_trial_combo_smooth a b).differentiable le_rfl (coreBumpArg K β hβ x)).hasDerivAt.comp x hD
  have h:=H.deriv
  change deriv (coreBumpCombo K β hβ a b) x=_ at h
  rw [h]
  change _*(1/L)=L⁻¹*_;ring
theorem interval_integral_rescale_real (f:ℝ→ℝ) {a L:ℝ} (hL:0<L) :
    (∫ x in a..(a+L),f ((x-a)/L))=L*(∫ t in (0:ℝ)..1,f t) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x=>f (x/L)) a,sub_self,add_sub_cancel_left,intervalIntegral.integral_comp_div f hL.ne',zero_div,div_self hL.ne',smul_eq_mul]
theorem set_integral_supported_interval {f:ℝ→ℝ} {a b:ℝ}
    (hA:0<a) (hB:b<1) (hAB:a<b) (hZ:∀ x∉Ioo a b,f x=0) :
    (∫ x in Ioo (0:ℝ) 1,f x)=∫ x in Ioo a b,f x := by
  rw [←integral_indicator measurableSet_Ioo,←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx:x∈Ioo a b
  · have hX:x∈Ioo (0:ℝ) 1:=⟨hA.trans hx.1,hx.2.trans hB⟩
    rw [indicator_of_mem hX,indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    by_cases hs:x∈Ioo (0:ℝ) 1 <;> simp [hs,hZ x hx]
#print axioms core_bump_length
#print axioms core_bump_arg_inside_iff
#print axioms core_bump_combo_smooth
#print axioms core_bump_combo_zero_near_outside
#print axioms core_bump_derivative
#print axioms interval_integral_rescale_real
#print axioms set_integral_supported_interval
end RobinFull
