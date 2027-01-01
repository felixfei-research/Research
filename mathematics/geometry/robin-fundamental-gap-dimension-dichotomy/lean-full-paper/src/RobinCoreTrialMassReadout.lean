import RobinTrialLineReadout
import RobinSliceModeExactReadout
import RobinAlignedFiberIntegrated
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal Interval
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1400000
def coreTrialSliceMass (K : DiameterAlignedBody) (β:ℝ) (g:ℝ→ℝ) (x:ℝ) :=
  sliceMass (K.floor x) (K.roof x) (fun t=>g x*sliceShiftMode (K.floor x) (K.roof x) β t)
theorem physical_core_trial_mass (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) {g:ℝ→ℝ}
    (hSupp:∀ x∉Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ),g x=0)
    (u:H1 (alignedRobinRegion K))
    (hu:(H1Mass (alignedRobinRegion K) u:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier] physicalCoreTrial K β hβ g) :
    ‖H1Mass (alignedRobinRegion K) u‖^2=
      ∫ x in Ioo (0:ℝ) 1,coreTrialSliceMass K β g x := by
  let J:=alignedRobinRegion K
  let f:=physicalCoreTrial K β hβ g
  have hF:MemLp f 2 (BulkMeasure J.carrier):=MemLp.ae_eq hu (Lp.memLp (H1Mass J u))
  have hN : ‖H1Mass J u‖^2=∫ z,(f z)^2 ∂BulkMeasure J.carrier := by
    rw [←show (Lp.memLp (H1Mass J u)).toLp (H1Mass J u)=H1Mass J u from Lp.toLp_coeFn _ _,real_memLp_norm_sq_integral]
    exact integral_congr_ae (hu.mono fun _ h=>congrArg (fun t:ℝ=>t^2) h)
  rw [hN,aligned_bulk_fubini K hF.integrable_sq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  unfold coreTrialSliceMass sliceMass
  rw [intervalIntegral.integral_of_le (aligned_width_positive K hx).le,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  change (physicalCoreTrial K β hβ g (planeCart x y))^2=(g x*sliceShiftMode (K.floor x) (K.roof x) β y)^2
  rw [physical_core_trial_value K hβ hSupp hx (Ioo_subset_Icc_self hy)]
theorem core_trial_slice_mass_bounds (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) {g:ℝ→ℝ} {x:ℝ}
    (hx:x∈Ioo (0:ℝ) 1) :
    (K.width x/4)*(g x)^2≤coreTrialSliceMass K β g x ∧ coreTrialSliceMass K β g x≤K.width x*(g x)^2 := by
  have H:=slice_mode_mass_bounds (β:=β) (aligned_width_positive K hx) hβ
  unfold coreTrialSliceMass sliceMass
  simp_rw [mul_pow,intervalIntegral.integral_const_mul]
  unfold sliceMass at H
  change K.width x/4≤_ ∧ _≤K.width x at H
  constructor
  · exact (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right H.1 (sq_nonneg (g x)))
  · exact (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right H.2 (sq_nonneg (g x)))
#print axioms physical_core_trial_mass
#print axioms core_trial_slice_mass_bounds
end RobinFull
