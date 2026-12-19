import GinibreEdgeGramInverse
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open NormedSpace MeasureTheory Filter Set
open scoped ENNReal Topology Real InnerProductSpace ComplexConjugate
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2000000

lemma edgeGramTerm_norm_precise (n : ℕ) (a u : ℝ) (hu : 0 ≤ u) :
    ‖edgeGramTerm n a u‖ ≤ Real.exp (2*(Real.sqrt 2-a)*u-u^2/(bulkN n)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro f
  unfold edgeGramTerm
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_pos _).le]
  have h1 := edgeTranslationStar_bound n u (edgeTranslation n u f)
  have h2 := edgeTranslation_bound n u f
  calc
    _ ≤ Real.exp (-2*a*u-u^2/(bulkN n)) * (Real.exp (|u| * Real.sqrt 2) *
          (Real.exp (|u| * Real.sqrt 2) * ‖f‖)) :=
      mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))
        (Real.exp_pos _).le
    _ = _ := by
      rw [abs_of_nonneg hu,←mul_assoc,←mul_assoc,← Real.exp_add,← Real.exp_add]
      congr 2
      ring
lemma edgeGramTerm_integrable_all (n : ℕ) (a : ℝ) :
    IntegrableOn (edgeGramTerm n a) (Ioi 0) := by
  let N := bulkN n
  have hN : 0 < N := bulkN_pos n
  let C := 2*(Real.sqrt 2-a)^2*N
  have hi : Integrable (fun u : ℝ => Real.exp C * Real.exp (-(1/(2*N))*u^2)) :=
    (integrable_exp_neg_mul_sq (b := 1/(2*N)) (by positivity)).const_mul _
  apply Integrable.mono hi.integrableOn (edgeGramTerm_continuous n a).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  refine (edgeGramTerm_norm_precise n a u (le_of_lt hu)).trans ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← Real.exp_add]
  apply Real.exp_le_exp.mpr
  apply le_of_mul_le_mul_left (a := 2*N) _ (by positivity)
  unfold C
  change 2*N*(2*(√2-a)*u-u^2/N) ≤ _
  field_simp [hN.ne']
  nlinarith [sq_nonneg (u-2*(Real.sqrt 2-a)*N)]

theorem edgeChartUnitary_Gram_all (n : ℕ) (a : ℝ) (f : BulkL2) :
    edgeGram n a (edgeChartUnitary n f) =
      edgeChartUnitary n (bulkFiniteGram (bulkN n) (bulkN_pos n) (Real.sqrt 2) 2 (by norm_num) a f) := by
  let U := edgeChartUnitary n
  have hU (c : ℝ) (x : BulkL2) : U (c • x) = c • U x := LinearMapClass.map_smul_of_tower U c x
  have hG := bulkFiniteGramTerm_integrable (bulkN n) (bulkN_pos n) (Real.sqrt 2) 2 (by norm_num) a
  have hT := edgeGramTerm_integrable_all n a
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

lemma edgeTranslation_adjoint (n : ℕ) (u : ℝ) :
    (edgeTranslation n u).adjoint = edgeTranslationStar n u := by
  unfold edgeTranslation edgeTranslationStar
  change star (NormedSpace.exp ℂ _) = NormedSpace.exp ℂ _
  rw [NormedSpace.star_exp,star_smul]
  change NormedSpace.exp ℂ (star (-(u:ℂ)*Complex.I) • (edgeLower n).adjoint) = _
  rw [edgeLower_adjoint]
  simp

lemma edgeGram_inner_integral (n : ℕ) (a : ℝ) (x y : BulkL2) :
    ⟪x,edgeGram n a y⟫_ℂ =
      ∫ u in Ioi 0, (Real.exp (-2*a*u-u^2/(bulkN n)):ℂ) *
        ⟪edgeTranslation n u x,edgeTranslation n u y⟫_ℂ := by
  unfold edgeGram
  rw [ContinuousLinearMap.integral_apply (edgeGramTerm_integrable_all n a) y]
  let L := innerSL ℂ x
  have hi : IntegrableOn (fun u => edgeGramTerm n a u y) (Ioi 0) :=
    (ContinuousLinearMap.apply ℂ BulkL2 y).integrable_comp (edgeGramTerm_integrable_all n a)
  change L (∫ u in Ioi 0, edgeGramTerm n a u y) = _
  rw [← L.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [] with u
  unfold L edgeGramTerm
  simp only [innerSL_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,← edgeTranslation_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

lemma edgeGram_qform (n : ℕ) (a : ℝ) (x : BulkL2) :
    RCLike.re ⟪x,edgeGram n a x⟫_ℂ =
      ∫ u in Ioi 0, Real.exp (-2*a*u-u^2/(bulkN n)) * ‖edgeTranslation n u x‖^2 := by
  have hi := ((innerSL ℂ x).integrable_comp
    ((ContinuousLinearMap.apply ℂ BulkL2 x).integrable_comp (edgeGramTerm_integrable_all n a)))
  have hEq (u : ℝ) : ⟪x,edgeGramTerm n a u x⟫_ℂ =
      (Real.exp (-2*a*u-u^2/(bulkN n)):ℂ)* ⟪edgeTranslation n u x,edgeTranslation n u x⟫_ℂ := by
    unfold edgeGramTerm
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,← edgeTranslation_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hI : IntegrableOn (fun u => (Real.exp (-2*a*u-u^2/(bulkN n)):ℂ) *
       ⟪edgeTranslation n u x,edgeTranslation n u x⟫_ℂ) (Ioi 0) := hi.congr (Eventually.of_forall hEq)
  rw [edgeGram_inner_integral,← integral_re hI]
  apply integral_congr_ae
  filter_upwards [] with u
  change ((Real.exp _ : ℂ)*⟪_,_⟫_ℂ).re = _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  congr 1
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

lemma edgeGram_coercive_all (n : ℕ) (a : ℝ) (f : BulkL2) :
    bulkPositiveBound a 2 * ‖f‖^2 ≤ RCLike.re ⟪f,edgeGram n a f⟫_ℂ := by
  let U := edgeChartUnitary n
  obtain ⟨g,rfl⟩ := U.surjective f
  change bulkPositiveBound a 2 * ‖U g‖^2 ≤ RCLike.re ⟪U g,edgeGram n a (U g)⟫_ℂ
  rw [LinearIsometryEquiv.norm_map,show edgeGram n a (U g) = U _ from edgeChartUnitary_Gram_all n a g,
    U.inner_map_map]
  apply bulkFiniteGram_coercive _ _ _ _ (by norm_num)
  unfold bulkN
  have hh : 0 ≤ (n:ℝ) := by positivity
  linarith

#print axioms edgeGram_qform
#print axioms edgeGram_coercive_all
end
end GinibreWall
