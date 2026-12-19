import GinibreEdgeCriticalTrial
import GinibreEdgeCriticalDefect
import GinibreBulkCriticalInverse

open MeasureTheory Filter Set
open scoped Topology Real InnerProductSpace SchwartzMap
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1500000

theorem edgeCritical_trial_form_limit (F : EdgeSmoothCutoff) (φ : 𝓢(ℝ, ℂ)) (g : BulkL2)
    (hg : Tendsto (fun n => edgeCriticalCut n F.funF φ) atTop (𝓝 g)) :
    Tendsto (fun n => RCLike.re ⟪edgeCriticalCut n F.funF φ,
      edgeGram n (Real.sqrt 2) (edgeCriticalCut n F.funF φ)⟫_ℂ) atTop
        (𝓝 ((2*Real.sqrt 2)⁻¹*‖g‖^2)) := by
  let a := Real.sqrt 2
  let x (n : ℕ) := edgeCriticalCut n F.funF φ
  let d (n : ℕ) := a⁻¹*‖edgeLower n (x n)-a • x n‖
  let M := 2*a*((F.valueBound * ‖bulkSchwartzLp φ‖) *
            (F.valueBound * ‖bulkSchwartzLp (bulkWeightX φ)‖ +
             2*(F.slopeBound * ‖bulkSchwartzLp (bulkD φ)‖) +
             8*F.lipBound * ‖bulkSchwartzLp φ‖))
  let C := a⁻¹^2 * M
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have hd (n : ℕ) : 0 ≤ d n := by unfold d; positivity
  have hds (n : ℕ) : d n ^ 2 ≤ C*(edgeDen n)⁻¹ := by
    unfold d C
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left (edgeCritical_cutoff_ladder_defect_sq n F φ) (sq_nonneg _)).trans_eq
    unfold M a
    change _ = _
    ring
  have hd2 : Tendsto (fun n => d n ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) hds
    simpa using edgeInvDen_tendsto.const_mul C
  have hd0 : Tendsto d atTop (𝓝 0) := by
    convert hd2.sqrt using 1
    · ext n; exact (Real.sqrt_sq (hd n)).symm
    · simp
  let J (n : ℕ) := Real.sqrt (Real.pi/(1/bulkN n))/2
  have hJnon (n : ℕ) : 0 ≤ J n := by unfold J; positivity
  have hJ (n : ℕ) : (edgeDen n)⁻¹*J n =
      (Real.sqrt Real.pi/2)*(bulkN n)^(-(1/6:ℝ)) := by
    unfold J edgeDen
    rw [show Real.pi/(1/bulkN n) = Real.pi*bulkN n by field_simp [(bulkN_pos n).ne'],
      Real.sqrt_mul Real.pi_pos.le,Real.sqrt_eq_rpow (bulkN n)]
    have he := Real.rpow_sub (bulkN_pos n) (1/2:ℝ) (2/3:ℝ)
    rw [show (1/2:ℝ)-2/3 = -(1/6:ℝ) by norm_num] at he
    rw [he,div_eq_mul_inv]
    ring
  have hJ0 : Tendsto (fun n => d n ^ 2 * J n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => mul_nonneg (sq_nonneg _) (hJnon n))
      (fun n => mul_le_mul_of_nonneg_right (hds n) (hJnon n))
    have hN : Tendsto bulkN atTop atTop := by
      unfold bulkN
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hh := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp hN).const_mul
      (C*(Real.sqrt Real.pi/2))
    simp only [mul_zero] at hh
    convert hh using 1
    ext n
    change (C*(edgeDen n)⁻¹)*J n = _
    rw [mul_assoc,hJ,←mul_assoc]
    rfl
  have herr : Tendsto (fun n => (2*d n*‖x n‖)*a⁻¹+d n^2*J n) atTop (𝓝 0) := by
    have hh : Tendsto x atTop (𝓝 g) := hg
    simpa using ((((hd0.const_mul (2:ℝ)).mul hh.norm).mul_const a⁻¹).add hJ0)
  let Q (n : ℕ) := RCLike.re ⟪x n,edgeGram n a (x n)⟫_ℂ
  let I (n : ℕ) := (∫ u in Ioi (0:ℝ), Real.exp (-2*a*u-u^2/bulkN n))*‖x n‖^2
  have hI : Tendsto I atTop (𝓝 ((2*a)⁻¹*‖g‖^2)) :=
    (bulkComplement_scalar_limit a ha).mul (hg.norm.pow 2)
  have hQI : Tendsto (fun n => Q n-I n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ herr
    intro n
    rw [Real.norm_eq_abs]
    exact edgeCritical_trial_form_bound n (x n)
  change Tendsto Q atTop (𝓝 _)
  simpa using hQI.add hI

#print axioms edgeCritical_trial_form_limit
end
end GinibreWall
