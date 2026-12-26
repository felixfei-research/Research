import LondonActualChargeEnergy
import Mathlib.Analysis.SpecificLimits.Basic

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

theorem actual_london_coulomb_kernel_nonneg (x y:E):0≤londonCoulombKernel x y:=inv_nonneg.mpr (norm_nonneg _)

theorem actual_london_coulomb_kernel_measurable (x:E):
    Measurable (londonCoulombKernel x):=by
  unfold londonCoulombKernel
  exact ((continuous_const.sub continuous_id).norm.measurable).inv

/-- Literal local inverse-distance singular integral bounded via
dyadic balls in actual 3D Haar measure, not a supplied kernel bound. -/
theorem actual_london_unit_coulomb_lintegral
    (hDim:Module.finrank ℝ E=3)(y:E):
    (∫⁻x in closedBall y 1,ENNReal.ofReal (londonCoulombKernel y x) ∂μ)≤
      ENNReal.ofReal (8/3:ℝ)*μ (closedBall (0:E) 1) := by
  let F:=fun n:ℕ=> (closedBall y (((1/2:ℝ))^n)).indicator
    (fun _ :E=>ENNReal.ofReal ((2:ℝ)^(n+1)))
  have hF(n:ℕ):Measurable (F n):=measurable_const.indicator measurableSet_closedBall
  have hPoint(x:E):(closedBall y 1).indicator (fun x=>ENNReal.ofReal (londonCoulombKernel y x)) x ≤∑'n,F n x:=by
    by_cases hx:x∈closedBall y 1
    · rw [indicator_of_mem hx]
      by_cases hn:‖y-x‖=0
      · simp [londonCoulombKernel,hn]
      · have hp:0<‖y-x‖:=(norm_nonneg _).lt_of_ne (Ne.symm hn)
        have hu:‖y-x‖≤1:=by
          rw [norm_sub_rev,←dist_eq_norm]
          exact mem_closedBall.mp hx
        obtain ⟨n,hn1,hn2⟩:=exists_nat_pow_near_of_lt_one hp hu
          (by norm_num:0<(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1)
        have hmem:x∈closedBall y ((1/2:ℝ)^n):=by
          rw [mem_closedBall,dist_eq_norm,norm_sub_rev]
          exact hn2
        refine (show ENNReal.ofReal (londonCoulombKernel y x)≤F n x from ?_).trans (ENNReal.le_tsum n)
        unfold F
        rw [indicator_of_mem hmem]
        apply ENNReal.ofReal_le_ofReal
        unfold londonCoulombKernel
        have H:‖y-x‖⁻¹≤((1/2:ℝ)^(n+1))⁻¹:=(inv_le_inv₀ hp (pow_pos (by norm_num) _)).2 hn1.le
        simpa only [inv_pow,one_div,inv_inv] using H
    · rw [indicator_of_notMem hx]
      exact zero_le _
  rw [←lintegral_indicator measurableSet_closedBall]
  refine (lintegral_mono hPoint).trans ?_
  rw [lintegral_tsum (fun n=>(hF n).aemeasurable)]
  have hInt(n:ℕ):(∫⁻x,F n x ∂μ)=ENNReal.ofReal (2*((1/4:ℝ)^n)) * μ (closedBall (0:E) 1):=by
    unfold F
    rw [lintegral_indicator_const measurableSet_closedBall,addHaar_closedBall' μ y (by positivity),hDim,←mul_assoc,
      ←ENNReal.ofReal_mul (by positivity)]
    congr 1
    congr 1
    calc
      (2:ℝ)^(n+1)*(((1/2:ℝ)^n)^3)=2*((2:ℝ)^n*(((1/2:ℝ)^3)^n)):=by
        rw [pow_succ,←pow_mul,Nat.mul_comm n 3,pow_mul]
        ring
      _=2*((1/4:ℝ)^n):=by rw [←mul_pow];norm_num
  simp_rw [hInt]
  rw [ENNReal.tsum_mul_right]
  have hSum:Summable (fun n:ℕ=>2*((1/4:ℝ)^n)):=
    (summable_geometric_of_norm_lt_one (by norm_num:‖(1/4:ℝ)‖<1)).mul_left 2
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity) hSum,tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem actual_london_unit_coulomb_integrable
    (hDim:Module.finrank ℝ E=3)(y:E):
    IntegrableOn (londonCoulombKernel y) (closedBall y 1) μ:=by
  apply (lintegral_ofReal_ne_top_iff_integrable (actual_london_coulomb_kernel_measurable y).aestronglyMeasurable
    (Eventually.of_forall (actual_london_coulomb_kernel_nonneg y))).1
  exact ne_of_lt ((actual_london_unit_coulomb_lintegral μ hDim y).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top))

#print axioms actual_london_coulomb_kernel_nonneg
#print axioms actual_london_coulomb_kernel_measurable
#print axioms actual_london_unit_coulomb_lintegral
#print axioms actual_london_unit_coulomb_integrable
end
end LondonLower
