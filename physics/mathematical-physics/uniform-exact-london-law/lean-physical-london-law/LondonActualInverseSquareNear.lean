import LondonActualSignedGreenEnergy

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Literal local inverse-square singular integral bounded via
dyadic balls in actual 3D Haar measure, not a supplied kernel bound. -/
theorem actual_london_unit_inverse_square_lintegral
    (hDim:Module.finrank ℝ E=3)(y:E):
    (∫⁻x in closedBall y 1,ENNReal.ofReal ((londonCoulombKernel y x)^2) ∂μ)≤
      ENNReal.ofReal (8:ℝ)*μ (closedBall (0:E) 1) := by
  let F:=fun n:ℕ=> (closedBall y (((1/2:ℝ))^n)).indicator
    (fun _ :E=>ENNReal.ofReal (((2:ℝ)^(n+1))^2))
  have hF(n:ℕ):Measurable (F n):=measurable_const.indicator measurableSet_closedBall
  have hPoint(x:E):(closedBall y 1).indicator (fun x=>ENNReal.ofReal ((londonCoulombKernel y x)^2)) x ≤∑'n,F n x:=by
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
        refine (show ENNReal.ofReal ((londonCoulombKernel y x)^2)≤F n x from ?_).trans (ENNReal.le_tsum n)
        unfold F
        rw [indicator_of_mem hmem]
        apply ENNReal.ofReal_le_ofReal
        unfold londonCoulombKernel
        have H:‖y-x‖⁻¹≤((1/2:ℝ)^(n+1))⁻¹:=(inv_le_inv₀ hp (pow_pos (by norm_num) _)).2 hn1.le
        exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (by simpa only [inv_pow,one_div,inv_inv] using H) 2
    · rw [indicator_of_notMem hx]
      exact zero_le _
  rw [←lintegral_indicator measurableSet_closedBall]
  refine (lintegral_mono hPoint).trans ?_
  rw [lintegral_tsum (fun n=>(hF n).aemeasurable)]
  have hInt(n:ℕ):(∫⁻x,F n x ∂μ)=ENNReal.ofReal (4*((1/2:ℝ)^n)) * μ (closedBall (0:E) 1):=by
    unfold F
    rw [lintegral_indicator_const measurableSet_closedBall,addHaar_closedBall' μ y (by positivity),hDim,←mul_assoc,
      ←ENNReal.ofReal_mul (by positivity)]
    congr 1
    congr 1
    calc
      ((2:ℝ)^(n+1))^2*(((1/2:ℝ)^n)^3)=4*(((2:ℝ)^n)^2*(((1/2:ℝ)^3)^n)):=by
        rw [show (2:ℝ)^(n+1)=(2:ℝ)^n*2 by exact pow_succ _ _,
          show (((1/2:ℝ)^n)^3)=(((1/2:ℝ)^3)^n) by rw [←pow_mul,←pow_mul,Nat.mul_comm n 3]]
        ring
      _=4*((1/2:ℝ)^n):=by
        rw [show (((2:ℝ)^n)^2)=(((2:ℝ)^2)^n) by rw [←pow_mul,←pow_mul,Nat.mul_comm n 2],←mul_pow]
        norm_num
  simp_rw [hInt]
  rw [ENNReal.tsum_mul_right]
  have hSum:Summable (fun n:ℕ=>4*((1/2:ℝ)^n)):=
    (summable_geometric_of_norm_lt_one (by norm_num:‖(1/2:ℝ)‖<1)).mul_left 4
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity) hSum,tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem actual_london_unit_inverse_square_integrable
    (hDim:Module.finrank ℝ E=3)(y:E):
    IntegrableOn (fun x=>(londonCoulombKernel y x)^2) (closedBall y 1) μ:=by
  apply (lintegral_ofReal_ne_top_iff_integrable ((actual_london_coulomb_kernel_measurable y).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall (fun x=>sq_nonneg (londonCoulombKernel y x)))).1
  exact ne_of_lt ((actual_london_unit_inverse_square_lintegral μ hDim y).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top))

#print axioms actual_london_unit_inverse_square_lintegral
#print axioms actual_london_unit_inverse_square_integrable
end
end LondonLower
