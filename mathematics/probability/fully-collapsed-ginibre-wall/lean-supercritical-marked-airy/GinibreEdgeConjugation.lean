import GinibreEdgeShiftIdentification
import GinibreEdgeGram

open NormedSpace MeasureTheory Filter Set
open scoped ENNReal Topology Real SchwartzMap ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1600000

lemma edgeChartUnitary_raise (n : ℕ) (f : BulkL2) :
    edgeRaise n (edgeChartUnitary n f) =
      edgeChartUnitary n (bulkFiniteRaise (bulkN n) (bulkN_pos n) (Real.sqrt 2) 2 (by norm_num) f) := by
  let U := edgeChartUnitary n
  apply ext_inner_right ℂ
  intro g
  obtain ⟨x,rfl⟩ := U.surjective g
  change ⟪edgeRaise n (U f),U x⟫_ℂ = ⟪U _,U x⟫_ℂ
  rw [← edgeLower_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have hL : edgeLower n (U x) = U (bulkFiniteLower (bulkN n) (bulkN_pos n) (Real.sqrt 2) 2 (by norm_num) x) :=
    edgeChartUnitary_lower n x
  rw [hL, U.inner_map_map,U.inner_map_map,← ContinuousLinearMap.adjoint_inner_left,
    bulkFiniteShift_adjoint]

private lemma ginibre_unitary_exp_intertwines (U : BulkL2 ≃ₗᵢ[ℂ] BulkL2) (S T : BulkEnd)
    (h : ∀ x, S (U x) = U (T x)) (f : BulkL2) :
    NormedSpace.exp ℂ S (U f) = U (NormedSpace.exp ℂ T f) := by
  have hpow (j : ℕ) : (S^j) (U f) = U ((T^j) f) := by
    induction j with
    | zero => simp
    | succ j hJ =>
      rw [pow_succ',pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hJ,h]
  rw [bulkOp_exp_eval, bulkOp_exp_eval]
  calc
    _ = ∑' j : ℕ, U (((j.factorial : ℂ)⁻¹) • (T^j) f) := by
      apply tsum_congr
      intro j
      rw [hpow,map_smul]
    _ = _ := U.toContinuousLinearEquiv.toContinuousLinearMap.map_tsum
      ((ContinuousLinearMap.apply ℂ BulkL2 f).hasSum
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T)).summable |>.symm

theorem edgeChartUnitary_translation (n : ℕ) (u : ℝ) (f : BulkL2) :
    edgeTranslation n u (edgeChartUnitary n f) =
      edgeChartUnitary n (bulkFiniteTranslation (bulkN n) (bulkN_pos n) (Real.sqrt 2) 2 (by norm_num) u f) := by
  unfold edgeTranslation bulkFiniteTranslation
  apply ginibre_unitary_exp_intertwines
  intro x
  simp only [ContinuousLinearMap.smul_apply,map_smul,edgeChartUnitary_lower]

theorem edgeChartUnitary_translationStar (n : ℕ) (u : ℝ) (f : BulkL2) :
    edgeTranslationStar n u (edgeChartUnitary n f) =
      edgeChartUnitary n (bulkFiniteTranslationStar (bulkN n) (bulkN_pos n) (Real.sqrt 2) 2 (by norm_num) u f) := by
  unfold edgeTranslationStar bulkFiniteTranslationStar
  apply ginibre_unitary_exp_intertwines
  intro x
  simp only [ContinuousLinearMap.smul_apply,map_smul,edgeChartUnitary_raise]

theorem edgeChartUnitary_Gram (n : ℕ) (a : ℝ) (ha : Real.sqrt 2 < a) (f : BulkL2) :
    edgeGram n a (edgeChartUnitary n f) =
      edgeChartUnitary n (bulkFiniteGram (bulkN n) (bulkN_pos n) (Real.sqrt 2) 2 (by norm_num) a f) := by
  let U := edgeChartUnitary n
  have hU (c : ℝ) (x : BulkL2) : U (c • x) = c • U x := LinearMapClass.map_smul_of_tower U c x
  have hG := bulkFiniteGramTerm_integrable (bulkN n) (bulkN_pos n) (Real.sqrt 2) 2 (by norm_num) a
  have hi := integrableOn_exp_mul_Ioi (a := 2*(Real.sqrt 2-a)) (by linarith) 0
  have hT : IntegrableOn (edgeGramTerm n a) (Ioi 0) := by
    apply Integrable.mono hi (edgeGramTerm_continuous n a).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact edgeGramTerm_bound n a u hu.le
  unfold edgeGram bulkFiniteGram
  rw [ContinuousLinearMap.integral_apply hT,ContinuousLinearMap.integral_apply hG]
  change _ = U.toContinuousLinearEquiv.toContinuousLinearMap (∫ u in Ioi 0, _)
  have haG : IntegrableOn
      (fun u => bulkFiniteGramTerm (bulkN n) (bulkN_pos n) (Real.sqrt 2) 2 (by norm_num) a u f)
      (Ioi 0) := (ContinuousLinearMap.apply ℂ BulkL2 f).integrable_comp hG
  rw [← U.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm haG]
  apply integral_congr_ae
  filter_upwards [] with u
  unfold edgeGramTerm bulkFiniteGramTerm
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply]
  change _ = U (_ • _)
  rw [hU,edgeChartUnitary_translation,edgeChartUnitary_translationStar]

#print axioms edgeChartUnitary_Gram
end
end GinibreWall
