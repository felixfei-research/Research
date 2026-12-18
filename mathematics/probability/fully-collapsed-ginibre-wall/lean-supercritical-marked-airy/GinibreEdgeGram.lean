import GinibreEdgeLower

open NormedSpace MeasureTheory Filter Set
open scoped ENNReal Topology Real SchwartzMap ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section

set_option maxHeartbeats 1600000

def edgeTranslation (n : ℕ) (u : ℝ) : BulkEnd :=
  NormedSpace.exp ℂ ((-(u:ℂ)*Complex.I) • edgeLower n)
def edgeTranslationStar (n : ℕ) (u : ℝ) : BulkEnd :=
  NormedSpace.exp ℂ (((u:ℂ)*Complex.I) • edgeRaise n)

lemma edgeTranslation_bound (n : ℕ) (u : ℝ) (f : BulkL2) :
    ‖edgeTranslation n u f‖ ≤ Real.exp (|u| *Real.sqrt 2)*‖f‖ := by
  apply bulkOp_exp_bound _ _ (by positivity)
  intro x
  simp only [ContinuousLinearMap.smul_apply,norm_smul,norm_mul,norm_neg,Complex.norm_real,
    Complex.norm_I,Real.norm_eq_abs,mul_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left (edgeLower_bound n x) (abs_nonneg _)

lemma edgeTranslationStar_bound (n : ℕ) (u : ℝ) (f : BulkL2) :
    ‖edgeTranslationStar n u f‖ ≤ Real.exp (|u| *Real.sqrt 2)*‖f‖ := by
  apply bulkOp_exp_bound _ _ (by positivity)
  intro x
  simp only [ContinuousLinearMap.smul_apply,norm_smul,norm_mul,Complex.norm_real,
    Complex.norm_I,Real.norm_eq_abs,mul_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left (edgeRaise_bound n x) (abs_nonneg _)

lemma edgeTranslation_limits (P : BulkEnd) (hself : P.adjoint = P)
    (hP : ∀ f, Tendsto (fun n => edgeProjector n f) atTop (𝓝 (P f))) (u : ℝ) (f : BulkL2) :
    Tendsto (fun n => edgeTranslation n u f) atTop
        (𝓝 (NormedSpace.exp ℂ ((-(u:ℂ)*Complex.I) • (Real.sqrt 2 • P)) f)) ∧
    Tendsto (fun n => edgeTranslationStar n u f) atTop
        (𝓝 (NormedSpace.exp ℂ (((u:ℂ)*Complex.I) • (Real.sqrt 2 • P)) f)) := by
  constructor
  · apply bulkOp_exp_strong _ _ (|u| *Real.sqrt 2) (by positivity) _ _ _
    · intro n x
      simp only [ContinuousLinearMap.smul_apply,norm_smul,norm_mul,norm_neg,Complex.norm_real,
        Complex.norm_I,Real.norm_eq_abs,mul_one,mul_assoc]
      exact mul_le_mul_of_nonneg_left (edgeLower_bound n x) (abs_nonneg _)
    · intro x
      exact (edgeLower_strong P hself hP x).const_smul (-(u:ℂ)*Complex.I)
  · apply bulkOp_exp_strong _ _ (|u| *Real.sqrt 2) (by positivity) _ _ _
    · intro n x
      simp only [ContinuousLinearMap.smul_apply,norm_smul,norm_mul,Complex.norm_real,
        Complex.norm_I,Real.norm_eq_abs,mul_one,mul_assoc]
      exact mul_le_mul_of_nonneg_left (edgeRaise_bound n x) (abs_nonneg _)
    · intro x
      exact (edgeRaise_strong P hP x).const_smul ((u:ℂ)*Complex.I)

def edgeGramTerm (n : ℕ) (a u : ℝ) : BulkEnd :=
   Real.exp (-2*a*u-u^2/(bulkN n)) • (edgeTranslationStar n u * edgeTranslation n u)

def edgeGram (n : ℕ) (a : ℝ) : BulkEnd := ∫ u in Ioi 0, edgeGramTerm n a u

lemma edgeGramTerm_bound (n : ℕ) (a u : ℝ) (hu : 0 ≤ u) :
    ‖edgeGramTerm n a u‖ ≤ Real.exp (2*(Real.sqrt 2-a)*u) := by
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
    _ ≤ _ := by
      rw [abs_of_nonneg hu,←mul_assoc,←mul_assoc,← Real.exp_add,← Real.exp_add]
      gcongr
      have hh : 0 ≤ u^2/(bulkN n) := div_nonneg (sq_nonneg _) (bulkN_pos n).le
      linarith
lemma edgeGramTerm_continuous (n : ℕ) (a : ℝ) : Continuous (edgeGramTerm n a) := by
  unfold edgeGramTerm edgeTranslation edgeTranslationStar
  apply Continuous.smul (by fun_prop)
  apply Continuous.mul (NormedSpace.exp_continuous.comp (by fun_prop))
    (NormedSpace.exp_continuous.comp (by fun_prop))

lemma edgeGramTerm_tendsto (P : BulkEnd) (hself : P.adjoint = P)
    (hP : ∀ f, Tendsto (fun n => edgeProjector n f) atTop (𝓝 (P f)))
    (a u : ℝ) (f : BulkL2) :
    Tendsto (fun n => edgeGramTerm n a u f) atTop (𝓝 (Real.exp (-2*a*u) • f)) := by
  let Z : BulkEnd := (((u:ℂ)*Complex.I) • (Real.sqrt 2 • P))
  have hL : (-(u:ℂ) * Complex.I) • (Real.sqrt 2 • P) = -Z := by
    change (-(u:ℂ) * Complex.I) • (Real.sqrt 2 • P) = _
    unfold Z
    rw [neg_mul,neg_smul]
  have hS := edgeTranslation_limits P hself hP u f
  let U := NormedSpace.exp ℂ Z
  let V := NormedSpace.exp ℂ (-Z)
  have hV : Tendsto (fun n => edgeTranslation n u f) atTop (𝓝 (V f)) := by
    rw [hL] at hS
    exact hS.1
  have hU (x : BulkL2) : Tendsto (fun n => edgeTranslationStar n u x) atTop (𝓝 (U x)) :=
    (edgeTranslation_limits P hself hP u x).2
  have hh : Tendsto (fun n => edgeTranslationStar n u (edgeTranslation n u f - V f))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => edgeTranslationStar_bound _ _ _)
    simpa using ((hV.sub (tendsto_const_nhds (x := V f))).norm).const_mul (Real.exp (|u| *Real.sqrt 2))
  have huv : U (V f) = f := by
    change (U * V) f = _
    have he : U * V = 1 := by
      unfold U V
      rw [← NormedSpace.exp_add_of_commute (Commute.refl Z).neg_right,add_neg_cancel,NormedSpace.exp_zero]
    rw [he,ContinuousLinearMap.one_apply]
  have ht : Tendsto (fun n => edgeTranslationStar n u (edgeTranslation n u f)) atTop (𝓝 f) := by
    simpa [map_sub,huv] using hh.add (hU (V f))
  have hi : Tendsto (fun n : ℕ => (bulkN n)⁻¹) atTop (𝓝 0) := by
    unfold bulkN
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hw : Tendsto (fun n : ℕ => Real.exp (-2*a*u-u^2/(bulkN n))) atTop (𝓝 (Real.exp (-2*a*u))) := by
    simp_rw [div_eq_mul_inv]
    simpa using (tendsto_const_nhds.sub (hi.const_mul (u^2))).rexp
  exact hw.smul ht

theorem edgeGram_strong (P : BulkEnd) (hself : P.adjoint = P)
    (hP : ∀ f, Tendsto (fun n => edgeProjector n f) atTop (𝓝 (P f)))
    (a : ℝ) (ha : Real.sqrt 2 < a) (f : BulkL2) :
    Tendsto (fun n => edgeGram n a f) atTop (𝓝 ((2*a)⁻¹ • f)) := by
  have hi := integrableOn_exp_mul_Ioi (a := 2*(Real.sqrt 2-a)) (by linarith) 0
  have hT (n : ℕ) : IntegrableOn (edgeGramTerm n a) (Ioi 0) := by
    apply Integrable.mono hi (edgeGramTerm_continuous n a).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact edgeGramTerm_bound n a u hu.le
  have hD : Tendsto (fun n => ∫ u in Ioi 0, edgeGramTerm n a u f) atTop
      (𝓝 (∫ u in Ioi 0, Real.exp (-2*a*u) • f)) := by
    apply tendsto_integral_of_dominated_convergence (fun u => Real.exp (2*(Real.sqrt 2-a)*u)*‖f‖)
    · intro n
      exact ((edgeGramTerm_continuous n a).clm_apply continuous_const).aestronglyMeasurable
    · exact hi.mul_const _
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact ((edgeGramTerm n a u).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (edgeGramTerm_bound n a u hu.le) (norm_nonneg _))
    · exact Eventually.of_forall (fun u => edgeGramTerm_tendsto P hself hP a u f)
  simp_rw [edgeGram,ContinuousLinearMap.integral_apply (hT _) f]
  have ha' : -2*a < 0 := by nlinarith [Real.sqrt_nonneg 2]
  rw [integral_smul_const,integral_exp_mul_Ioi ha'] at hD
  simpa [div_eq_mul_inv] using hD

#print axioms edgeGram_strong
end
end GinibreWall
