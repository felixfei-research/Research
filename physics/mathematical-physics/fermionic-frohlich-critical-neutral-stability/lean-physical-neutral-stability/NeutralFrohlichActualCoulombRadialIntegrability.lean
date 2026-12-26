import NeutralFrohlichActualUnitProfileScalar
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Actual locally integrable singular Coulomb profile and square
integrable exterior. True three-dimensional radial volume formula. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal
namespace NeutralFrohlichGram

theorem physical_radial_core_integrable (R : ℝ) (hR:0<R) :
    Integrable (fun x : PhysSpace=>(Iic R).indicator (fun r : ℝ=>(r^2)⁻¹) ‖x‖) volume := by
  let f (r : ℝ) := (Iic R).indicator (fun u : ℝ=>(u^2)⁻¹) r
  have hdim : Module.finrank ℝ PhysSpace=3 := by simp [PhysSpace]
  change Integrable (f ‖·‖) volume
  rw [integrable_fun_norm_addHaar volume,hdim]
  have hI : Integrable (fun r : ℝ=>(Ioc 0 R).indicator (fun _=>1:ℝ→ℝ) r) volume := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by simp [Real.volume_Ioc])
  apply hI.integrableOn.congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
  norm_num [smul_eq_mul]
  unfold f
  by_cases h:r≤R
  · rw [indicator_of_mem (show r∈Ioc 0 R from ⟨hr,h⟩),indicator_of_mem (show r∈Iic R from h)]
    field_simp [(show 0<r from hr).ne']
  · have hh:r∉Ioc 0 R := fun ht=>h ht.2
    rw [indicator_of_notMem hh,indicator_of_notMem (show r∉Iic R from h),mul_zero]

theorem physical_radial_tail_square_integrable (R : ℝ) (hR:0<R) :
    Integrable (fun x : PhysSpace=>(Ioi R).indicator (fun r : ℝ=>(r^2)⁻¹^2) ‖x‖) volume := by
  let f (r : ℝ) := (Ioi R).indicator (fun u : ℝ=>(u^2)⁻¹^2) r
  have hdim : Module.finrank ℝ PhysSpace=3 := by simp [PhysSpace]
  change Integrable (f ‖·‖) volume
  rw [integrable_fun_norm_addHaar volume,hdim]
  have hi0 := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hR
  have hI : Integrable (fun r : ℝ=>(Ioi R).indicator (fun u : ℝ=>(u^2)⁻¹) r) volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    apply hi0.congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    rw [Real.rpow_neg (hR.trans hr).le]
    exact congrArg Inv.inv (Real.rpow_natCast r 2)
  apply hI.integrableOn.congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
  norm_num [smul_eq_mul]
  unfold f
  by_cases h:r∈Ioi R
  · rw [indicator_of_mem h,indicator_of_mem h]
    field_simp [(show 0<r from hr).ne']
  · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]

theorem physical_coulomb_unit_core_integrable (R : ℝ) (hR:0<R) :
    IntegrableOn (physicalCoulombField 0) (Metric.closedBall (0:PhysSpace) R) := by
  have h := (physical_radial_core_integrable R hR).const_mul (Real.pi*Real.sqrt Real.pi)⁻¹
  rw [←integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
  apply h.congr
  exact Eventually.of_forall fun x=>by
    dsimp only
    by_cases hx:‖x‖≤R
    · have hx' : x∈Metric.closedBall (0:PhysSpace) R := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
      rw [indicator_of_mem (show ‖x‖∈Iic R from hx),indicator_of_mem hx']
      simp [physicalCoulombField]
    · have hx' : x∉Metric.closedBall (0:PhysSpace) R := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
      rw [indicator_of_notMem (show ‖x‖∉Iic R from hx),indicator_of_notMem hx',mul_zero]

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.physical_radial_core_integrable
#print axioms NeutralFrohlichGram.physical_radial_tail_square_integrable
#print axioms NeutralFrohlichGram.physical_coulomb_unit_core_integrable
