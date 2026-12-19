import GinibreEdgeCriticalCommutator

open NormedSpace MeasureTheory Filter Set
open scoped ENNReal Topology Real SchwartzMap ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2000000

/-- The required uniform bound on position times a smooth negative spectral cutoff.
It is derived from the exact finite scaled ladder, not assumed. -/
theorem edgeCritical_cutoff_position_bound (n : ℕ) (F : EdgeSmoothCutoff) (φ : 𝓢(ℝ, ℂ)) :
    ‖bulkSchwartzLp (bulkWeightX (edgeCriticalCutSchwartz n F.funF φ))‖ ≤
      F.valueBound * ‖bulkSchwartzLp (bulkWeightX φ)‖ +
      2 * (F.slopeBound * ‖bulkSchwartzLp (bulkD φ)‖) +
      (8*F.lipBound) * ‖bulkSchwartzLp φ‖ := by
  let B := (edgePhysicalBasis n).repr
  let p := B (bulkSchwartzLp φ)
  let v := B (bulkSchwartzLp (bulkWeightX φ))
  let d := B (bulkSchwartzLp (bulkD φ))
  let U := edgeBoundedSeqMul (fun j => F.funF (edgeShiftedEigen n j)) F.valueBound F.valueBound_pos
    (fun j => F.value_bound _)
  let D := edgeBoundedSeqMul (fun j => F.slope (edgeShiftedEigen n j)) F.slopeBound F.slopeBound_pos
    (fun j => F.slope_bound _)
  let R := edgeBoundedSeqMul (edgeRemPlus n F) (4*F.lipBound) (mul_pos (by norm_num) F.lipBound_pos)
    (edgeRemPlus_bound n F)
  let S := edgeBoundedSeqMul (edgeRemMinus n F) (4*F.lipBound) (mul_pos (by norm_num) F.lipBound_pos)
    (edgeRemMinus_bound n F)
  have hE : B (bulkSchwartzLp (bulkWeightX (edgeCriticalCutSchwartz n F.funF φ))) =
      U v + (2:ℂ) • D d + R (bulkSeqDown p) + bulkSeqUp (S p) := by
    ext j
    simp only [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    change edgeSchwartzCoeff n (bulkWeightX (edgeCriticalCutSchwartz n F.funF φ)) j = _
    rw [edgeCritical_comm_coeff]
    unfold U D R
    simp only [edgeBoundedSeqMul_apply]
    have hDown (k : ℕ) : bulkSeqDown p k = p (k+1) := rfl
    simp only [hDown]
    cases j with
    | zero =>
      change _ = _ + bulkSeqUpLM (S p) 0
      rw [bulkSeqUpLM_zero]
      simp only [v,d,p,B,edgeSchwartzCoeff,mul_assoc]
    | succ j =>
      change _ = _ + bulkSeqUpLM (S p) (j+1)
      rw [bulkSeqUpLM_succ]
      unfold S
      rw [edgeBoundedSeqMul_apply]
      simp only [v,d,p,B,edgeSchwartzCoeff,mul_assoc]
  have hU := edgeBoundedSeqMul_bound (fun j => F.funF (edgeShiftedEigen n j)) F.valueBound
    F.valueBound_pos (fun j => F.value_bound _) v
  have hD := edgeBoundedSeqMul_bound (fun j => F.slope (edgeShiftedEigen n j)) F.slopeBound
    F.slopeBound_pos (fun j => F.slope_bound _) d
  have hR : ‖R (bulkSeqDown p)‖ ≤ (4*F.lipBound)*‖p‖ :=
    (edgeBoundedSeqMul_bound _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (bulkSeqDown_bound p) (mul_nonneg (by norm_num) F.lipBound_pos.le))
  have hS : ‖bulkSeqUp (S p)‖ ≤ (4*F.lipBound)*‖p‖ := by
    change ‖bulkSeqUpLM (S p)‖ ≤ _
    rw [bulkSeqUp_norm]
    exact edgeBoundedSeqMul_bound _ _ _ _ _
  have hD' : ‖(2:ℂ) • D d‖ ≤ 2*(F.slopeBound*‖d‖) := by
    rw [norm_smul,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left hD (by norm_num)
  rw [← B.norm_map (bulkSchwartzLp (bulkWeightX (edgeCriticalCutSchwartz n F.funF φ))),hE]
  have hSums := (norm_add_le (U v + (2:ℂ) • D d + R (bulkSeqDown p)) (bulkSeqUp (S p))).trans
    (add_le_add ((norm_add_le (U v+(2:ℂ) • D d) (R (bulkSeqDown p))).trans
      (add_le_add ((norm_add_le (U v) ((2:ℂ) • D d)).trans (add_le_add hU hD')) hR)) hS)
  unfold v d p at hSums
  simp only [LinearIsometryEquiv.norm_map] at hSums
  linarith

#print axioms edgeCritical_cutoff_position_bound
end
end GinibreWall
