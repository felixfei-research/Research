import GinibreEdgeShift

open MeasureTheory Filter Set
open scoped ENNReal Topology Real SchwartzMap ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section

set_option maxHeartbeats 1500000

lemma edgeLower_adjoint (n : ℕ) : (edgeLower n).adjoint = edgeRaise n := by
  unfold edgeLower edgeRaise
  change star (_ • _) = _
  rw [star_smul]
  change _ • (bulkFiniteLower _ _ _ _ _).adjoint = _
  rw [bulkFiniteShift_adjoint, star_trivial]

lemma edgeLower_bound (n : ℕ) (x : BulkL2) : ‖edgeLower n x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  unfold edgeLower
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos (show 0 < edgeRatio n from inv_pos.mpr (edgeScale_pos n))]
  refine (mul_le_mul_of_nonneg_left (bulkFiniteLower_bound _ _ _ _ _ _) (inv_pos.mpr (edgeScale_pos n)).le).trans_eq ?_
  change edgeRatio n * _ = _
  rw [← mul_assoc, edgeRatio_energy]

lemma edgeLower_after_projection (n : ℕ) (f : BulkL2) :
    edgeLower n (edgeProjector n f) = edgeLower n f := by
  unfold edgeLower
  simp only [ContinuousLinearMap.smul_apply]
  apply congrArg ((edgeRatio n) • ·)
  unfold edgeProjector
  apply (bulkPhysicalBasis (edgeModelN n) (edgeModelN_pos n) (edgeCenter n)).repr.injective
  ext j
  rw [bulkFiniteLower_coeff,bulkFiniteLower_coeff,bulkDefFiniteCutoff_coeff,bulkThresholdFn,bulkFinR]
  have he : 0 ≤ bulkOscEigen (edgeModelN n) (j+1) := by unfold bulkOscEigen; exact div_nonneg (by positivity) (edgeModelN_pos n).le
  simp only [bulk_inv_threshold_iff _ _ (edgeEnergy_pos n) he]
  split_ifs <;> simp

/-- The true cut-off lowering operator is forced to converge strongly by exact adjoint
pairing on the limit and its sharp norm bound on the projected input. -/
theorem edgeLower_strong (P : BulkEnd) (hself : P.adjoint = P)
    (hP : ∀ f, Tendsto (fun n => edgeProjector n f) atTop (𝓝 (P f))) (f : BulkL2) :
    Tendsto (fun n => edgeLower n f) atTop (𝓝 (Real.sqrt 2 • P f)) := by
  let y : BulkL2 := Real.sqrt 2 • P f
  have hW : Tendsto (fun n => ⟪edgeLower n f,y⟫_ℂ) atTop (𝓝 ⟪y,y⟫_ℂ) := by
    have hA : Tendsto (fun n => ⟪f,edgeRaise n y⟫_ℂ) atTop (𝓝 ⟪f,Real.sqrt 2 • P y⟫_ℂ) :=
      (tendsto_const_nhds (x := f)).inner (edgeRaise_strong P hP y)
    have hh : ⟪f, Real.sqrt 2 • P y⟫_ℂ = ⟪y,y⟫_ℂ := by
      change ⟪f, ((Real.sqrt 2 : ℝ):ℂ) • P y⟫_ℂ =
        ⟪((Real.sqrt 2 : ℝ):ℂ) • P f,y⟫_ℂ
      rw [inner_smul_left,inner_smul_right]
      change (Real.sqrt 2 : ℂ) * ⟪f,P y⟫_ℂ =
        starRingEnd ℂ (Real.sqrt 2 : ℂ) * ⟪P f,y⟫_ℂ
      rw [Complex.conj_ofReal, ← ContinuousLinearMap.adjoint_inner_left, hself]
    rw [← hh]
    simpa only [← edgeLower_adjoint,ContinuousLinearMap.adjoint_inner_right] using hA
  have hB : ∀ n, ‖edgeLower n f‖ ≤ Real.sqrt 2 * ‖edgeProjector n f‖ := by
    intro n
    rw [← edgeLower_after_projection n f]
    exact edgeLower_bound _ _
  have hRe : Tendsto (fun n => RCLike.re ⟪edgeLower n f,y⟫_ℂ) atTop (𝓝 (‖y‖^2)) := by
    have h := ((RCLike.reCLM (K := ℂ)).continuous.tendsto _).comp hW
    change Tendsto (fun n => RCLike.re ⟪edgeLower n f,y⟫_ℂ) atTop
      (𝓝 (RCLike.re ⟪y,y⟫_ℂ)) at h
    simpa only [inner_self_eq_norm_sq] using h
  have hNorm : Tendsto (fun n => (Real.sqrt 2 * ‖edgeProjector n f‖)^2 -
      2*RCLike.re ⟪edgeLower n f,y⟫_ℂ + ‖y‖^2) atTop (𝓝 0) := by
    have hy : ‖y‖ = Real.sqrt 2 * ‖P f‖ := by
      unfold y
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hh := (((hP f).norm.const_mul (Real.sqrt 2)).pow 2).sub (hRe.const_mul 2)
    convert hh.add (tendsto_const_nhds (x := ‖y‖^2)) using 1 <;> rw [← hy] <;> ring
  have hq : Tendsto (fun n => ‖edgeLower n f-y‖^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) _ hNorm
    intro n
    rw [norm_sub_sq (𝕜 := ℂ)]
    gcongr
    exact hB n
  have hz : Tendsto (fun n => edgeLower n f-y) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hq)
  simpa only [sub_add_cancel,zero_add] using hz.add (tendsto_const_nhds (x := y))

#print axioms edgeLower_strong
end
end GinibreWall
