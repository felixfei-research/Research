import GinibreEdgeCriticalForms

open MeasureTheory Filter Set
open scoped Topology Real InnerProductSpace ComplexConjugate
namespace GinibreWall
noncomputable section

def edgeQuad (T : BulkEnd) (x : BulkL2) : ℝ := (⟪x,T x⟫_ℂ).re

lemma edgeGram_symm_form (n : ℕ) (a : ℝ) (x y : BulkL2) :
    ⟪x,edgeGram n a y⟫_ℂ = ⟪edgeGram n a x,y⟫_ℂ := by
  conv_rhs => rw [← inner_conj_symm (edgeGram n a x) y]
  rw [edgeGram_inner_integral,edgeGram_inner_integral,← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [map_mul,Complex.conj_ofReal,inner_conj_symm]

lemma edgeGram_pos (n : ℕ) (a : ℝ) (x : BulkL2) : 0 ≤ edgeQuad (edgeGram n a) x :=
  (by unfold bulkPositiveBound; positivity : 0 ≤ bulkPositiveBound a 2 * ‖x‖^2).trans
    (edgeGram_coercive_all n a x)

lemma edgeGram_le_parameter (n : ℕ) {a b : ℝ} (hab : a ≤ b) (x : BulkL2) :
    edgeQuad (edgeGram n b) x ≤ edgeQuad (edgeGram n a) x := by
  have hInt (c : ℝ) :
      IntegrableOn (fun u => Real.exp (-2*c*u-u^2/(bulkN n))*‖edgeTranslation n u x‖^2)
        (Ioi 0) := by
    let A := innerSL ℂ x
    have h := Complex.reCLM.integrable_comp
      (A.integrable_comp ((ContinuousLinearMap.apply ℂ BulkL2 x).integrable_comp
        (edgeGramTerm_integrable_all n c)))
    apply h.congr
    filter_upwards [] with u
    change (⟪x,edgeGramTerm n c u x⟫_ℂ).re = _
    unfold edgeGramTerm
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,← edgeTranslation_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    change ((Real.exp _ : ℂ)*⟪_,_⟫_ℂ).re = _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact congrArg (Real.exp (-2*c*u-u^2/bulkN n) * ·)
      (norm_sq_eq_re_inner (𝕜 := ℂ) (edgeTranslation n u x)).symm
  change RCLike.re ⟪x,edgeGram n b x⟫_ℂ ≤ RCLike.re ⟪x,edgeGram n a x⟫_ℂ
  rw [edgeGram_qform,edgeGram_qform]
  refine integral_mono_ae (hInt b) (hInt a) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  apply sub_le_sub_right
  exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hu)

lemma edgeGram_isUnit (n : ℕ) (a : ℝ) : IsUnit (edgeGram n a) :=
  bulkCoercive_isUnit _ _ (Real.exp_pos _) (edgeGram_coercive_all n a)

lemma edgeGram_inverse_apply (n : ℕ) (a : ℝ) (f : BulkL2) :
    edgeGram n a (Ring.inverse (edgeGram n a) f) = f := by
  rw [← ContinuousLinearMap.mul_apply,Ring.mul_inverse_cancel _ (edgeGram_isUnit n a),
    ContinuousLinearMap.one_apply]

lemma edgeInverse_symm_form (n : ℕ) (a : ℝ) (x y : BulkL2) :
    ⟪x,Ring.inverse (edgeGram n a) y⟫_ℂ = ⟪Ring.inverse (edgeGram n a) x,y⟫_ℂ := by
  have hx := edgeGram_inverse_apply n a x
  have hy := edgeGram_inverse_apply n a y
  calc
    _ = ⟪edgeGram n a (Ring.inverse (edgeGram n a) x),Ring.inverse (edgeGram n a) y⟫_ℂ := by rw [hx]
    _ = _ := by rw [← edgeGram_symm_form,hy]

lemma edgeGram_variational_difference (n : ℕ) (a : ℝ) (f g : BulkL2) :
    edgeQuad (Ring.inverse (edgeGram n a)) f -
      (2* (⟪f,g⟫_ℂ).re-edgeQuad (edgeGram n a) g) =
        edgeQuad (edgeGram n a) (g-Ring.inverse (edgeGram n a) f) := by
  let v := Ring.inverse (edgeGram n a) f
  have h : edgeGram n a v = f := edgeGram_inverse_apply n a f
  change (⟪f,v⟫_ℂ).re - (2*(⟪f,g⟫_ℂ).re - (⟪g,edgeGram n a g⟫_ℂ).re) =
      (⟪g-v,edgeGram n a (g-v)⟫_ℂ).re
  rw [map_sub,h,inner_sub_left,inner_sub_right,inner_sub_right,
    edgeGram_symm_form n a v g,h]
  have hm : (⟪g,f⟫_ℂ).re = (⟪f,g⟫_ℂ).re := by rw [← inner_conj_symm g f,Complex.conj_re]
  have hv : (⟪v,f⟫_ℂ).re = (⟪f,v⟫_ℂ).re := by rw [← inner_conj_symm v f,Complex.conj_re]
  simp only [Complex.sub_re,hm,hv]
  ring

lemma edgeGram_variational (n : ℕ) (a : ℝ) (f g : BulkL2) :
    2*(⟪f,g⟫_ℂ).re-edgeQuad (edgeGram n a) g ≤
      edgeQuad (Ring.inverse (edgeGram n a)) f := by
  apply sub_nonneg.mp
  rw [edgeGram_variational_difference]
  exact edgeGram_pos n a _

lemma edgeInverse_mono_parameter (n : ℕ) {a b : ℝ} (hab : a ≤ b) (f : BulkL2) :
    edgeQuad (Ring.inverse (edgeGram n a)) f ≤
      edgeQuad (Ring.inverse (edgeGram n b)) f := by
  let g := Ring.inverse (edgeGram n a) f
  have h := edgeGram_variational_difference n a f g
  have hz : g-Ring.inverse (edgeGram n a) f = 0 := sub_self _
  rw [hz] at h
  simp only [edgeQuad,map_zero,inner_zero_left,Complex.zero_re,sub_eq_zero] at h
  change (⟪f,Ring.inverse (edgeGram n a) f⟫_ℂ).re ≤ _
  rw [h]
  exact (sub_le_sub_left (edgeGram_le_parameter n hab g) _).trans (edgeGram_variational n b f g)

#print axioms edgeInverse_mono_parameter
end
end GinibreWall
