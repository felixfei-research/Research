import ASEP1DArrowShiftOrthogonal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def arrowShiftAverage (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (n:ℕ):LineArrowProductL2 ρ hρ hρ1 S→L[ℝ]LineArrowProductL2 ρ hρ hρ1 S:=
  ((n:ℝ)+1)⁻¹ • ∑j∈Finset.range (n+1),(arrowProductShiftHilbert ρ hρ hρ1 S (j:ℤ)).toContinuousLinearMap
theorem arrowShiftAverage_apply (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (n:ℕ) (x:LineArrowProductL2 ρ hρ hρ1 S):
    arrowShiftAverage ρ hρ hρ1 S n x=((n:ℝ)+1)⁻¹ • ∑j∈Finset.range (n+1),arrowProductShiftHilbert ρ hρ hρ1 S (j:ℤ) x:=by
  unfold arrowShiftAverage
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,LinearIsometry.coe_toContinuousLinearMap]
theorem arrowShiftAverage_bound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (n:ℕ) (x:LineArrowProductL2 ρ hρ hρ1 S):
    ‖arrowShiftAverage ρ hρ hρ1 S n x‖≤‖x‖:=by
  rw [arrowShiftAverage_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
  simp only [LinearIsometry.norm_map,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
theorem arrowShiftAverage_singleEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (n:ℕ) (e:S×ℤ) (x:LineL2 ρ hρ hρ1):
    ‖arrowShiftAverage ρ hρ hρ1 S n (arrowProductEmbedding ρ hρ hρ1 S (lp.single 2 e x))‖^2=‖x‖^2/((n:ℝ)+1):=by
  let Y:=fun j:ℕ=>arrowProductShiftHilbert ρ hρ hρ1 S (j:ℤ) (arrowProductEmbedding ρ hρ hρ1 S (lp.single 2 e x))
  have hY(j:ℕ):‖Y j‖=‖x‖:=by unfold Y;rw [LinearIsometry.norm_map,LinearIsometry.norm_map,lp.norm_single (by norm_num)]
  have E:‖∑j∈Finset.range (n+1),Y j‖^2=((n:ℝ)+1)*‖x‖^2:=by
    rw [←real_inner_self_eq_norm_sq,sum_inner]
    simp_rw [inner_sum]
    have H(j:ℕ)(hj:j∈Finset.range (n+1)):(∑k∈Finset.range (n+1),inner ℝ (Y j) (Y k))=‖x‖^2:=by
      rw [Finset.sum_eq_single j,real_inner_self_eq_norm_sq,hY]
      · intro k hk hkj
        exact arrowProductShift_singleOrthogonal ρ hρ hρ1 S _ _ (by exact_mod_cast Ne.symm hkj) e x
      · exact fun h=>False.elim (h hj)
    rw [Finset.sum_congr rfl H,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [arrowShiftAverage_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change (((n:ℝ)+1)⁻¹*‖∑j∈Finset.range (n+1),Y j‖)^2=_
  rw [mul_pow,E]
  field_simp
theorem arrowShiftAverage_singleTendsto (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (e:S×ℤ) (x:LineL2 ρ hρ hρ1):
    Tendsto (fun n=>arrowShiftAverage ρ hρ hρ1 S n (arrowProductEmbedding ρ hρ hρ1 S (lp.single 2 e x))) atTop (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have H:Tendsto (fun n:ℕ=>‖x‖^2/((n:ℝ)+1)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have E:=Real.continuous_sqrt.continuousAt.tendsto.comp H
  change Tendsto (fun n:ℕ=>Real.sqrt (‖x‖^2/((n:ℝ)+1))) atTop (𝓝 (Real.sqrt 0)) at E
  simp_rw [←arrowShiftAverage_singleEnergy ρ hρ hρ1 S _ e x,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),Real.sqrt_zero] at E
  exact E
#print axioms arrowShiftAverage_apply
#print axioms arrowShiftAverage_bound
#print axioms arrowShiftAverage_singleEnergy
#print axioms arrowShiftAverage_singleTendsto
end
end ASEP1D
