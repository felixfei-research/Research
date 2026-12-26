import LondonActualCoulombFarGradient

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Genuine 3D square-integrable inverse-square far field:
the fourth inverse norm on the exterior of the unit ball has
finite Haar integral, obtained by actual dyadic shells. -/
theorem actual_london_inverse_fourth_tail_lintegral (hDim:Module.finrank ℝ E=3):
    (∫⁻x in (closedBall (0:E) 1)ᶜ,ENNReal.ofReal ((‖x‖⁻¹)^4) ∂μ)≤
      ENNReal.ofReal (16:ℝ)*μ (closedBall (0:E) 1):=by
  let S:=(closedBall (0:E) 1)ᶜ
  let F:=fun n:ℕ=>(closedBall (0:E) ((2:ℝ)^(n+1))).indicator
    (fun _ : E=>ENNReal.ofReal ((((1/2:ℝ)^n)^4)))
  have hF(n:ℕ):Measurable (F n):=measurable_const.indicator measurableSet_closedBall
  have hPoint(x:E):S.indicator (fun x=>ENNReal.ofReal ((‖x‖⁻¹)^4)) x≤∑'n,F n x:=by
    by_cases hx:x∈S
    · rw [indicator_of_mem hx]
      have H:1<‖x‖:=by
        have hh:¬dist x (0:E)≤1:=fun H=>hx (mem_closedBall.mpr H)
        rw [dist_zero_right] at hh
        exact lt_of_not_ge hh
      have hp:0<‖x‖:=(zero_lt_one:0<(1:ℝ)).trans H
      have hi:0<‖x‖⁻¹:=inv_pos.mpr hp
      have h1:‖x‖⁻¹≤1:=inv_le_one_of_one_le₀ H.le
      obtain ⟨n,hn1,hn2⟩:=exists_nat_pow_near_of_lt_one hi h1
        (by norm_num:0<(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1)
      have hR:‖x‖< (2:ℝ)^(n+1):=by
        have H1:((2:ℝ)^(n+1))⁻¹<‖x‖⁻¹:=by simpa only [inv_pow,one_div] using hn1
        exact (inv_lt_inv₀ (pow_pos (by norm_num) _) hp).mp H1
      have hmem:x∈closedBall (0:E) ((2:ℝ)^(n+1)):=by rw [mem_closedBall,dist_zero_right];exact hR.le
      refine (show ENNReal.ofReal ((‖x‖⁻¹)^4)≤F n x from ?_).trans (ENNReal.le_tsum n)
      unfold F
      rw [indicator_of_mem hmem]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hi.le hn2 4)
    · rw [indicator_of_notMem hx];exact zero_le _
  rw [←lintegral_indicator measurableSet_closedBall.compl]
  refine (lintegral_mono hPoint).trans ?_
  rw [lintegral_tsum (fun n=>(hF n).aemeasurable)]
  have hInt(n:ℕ):(∫⁻x,F n x ∂μ)=ENNReal.ofReal (8*((1/2:ℝ)^n))*μ (closedBall (0:E) 1):=by
    unfold F
    rw [lintegral_indicator_const measurableSet_closedBall,addHaar_closedBall' μ 0 (by positivity),hDim,←mul_assoc,
      ←ENNReal.ofReal_mul (by positivity)]
    congr 1
    congr 1
    calc
      (((1/2:ℝ)^n)^4)*(((2:ℝ)^(n+1))^3)=8*((1/2:ℝ)^n)*((((1/2:ℝ)^n)*((2:ℝ)^n))^3):=by rw [pow_succ];ring
      _=8*((1/2:ℝ)^n):=by rw [←mul_pow];norm_num
  simp_rw [hInt]
  rw [ENNReal.tsum_mul_right]
  have hSum:Summable (fun n:ℕ=>8*((1/2:ℝ)^n)):=
    (summable_geometric_of_norm_lt_one (by norm_num:‖(1/2:ℝ)‖<1)).mul_left 8
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity) hSum,tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem actual_london_inverse_fourth_tail_integrable (hDim:Module.finrank ℝ E=3):
    IntegrableOn (fun x:E=>(‖x‖⁻¹)^4) (closedBall (0:E) 1)ᶜ μ:=by
  have hm:Measurable (fun x:E=>(‖x‖⁻¹)^4):=by fun_prop
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (Eventually.of_forall (fun x=>by positivity))).1
  exact ne_of_lt ((actual_london_inverse_fourth_tail_lintegral μ hDim).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top))

#print axioms actual_london_inverse_fourth_tail_lintegral
#print axioms actual_london_inverse_fourth_tail_integrable
end
end LondonLower
