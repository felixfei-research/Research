import GinibreBulkExponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Set Metric
open scoped Real ENNReal Topology

namespace GinibreWall
noncomputable section

def bulkFiniteGramTerm (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (a u : ℝ) : BulkEnd :=
  Real.exp (-2*a*u-u^2/N) •
    (bulkFiniteTranslationStar N hN y₀ e he u * bulkFiniteTranslation N hN y₀ e he u)

def bulkLimitGramTerm (y₀ e : ℝ) (he : 0 < e) (a u : ℝ) : BulkEnd :=
  Real.exp (-2*a*u) • (bulkLimitTranslationStar y₀ e he u * bulkLimitTranslation y₀ e he u)

def bulkFiniteGram (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (a : ℝ) : BulkEnd :=
  ∫ u in Ioi 0, bulkFiniteGramTerm N hN y₀ e he a u

def bulkLimitGram (y₀ e : ℝ) (he : 0 < e) (a : ℝ) : BulkEnd :=
  ∫ u in Ioi 0, bulkLimitGramTerm y₀ e he a u

lemma bulkFiniteGramTerm_continuous (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (a : ℝ) :
    Continuous (bulkFiniteGramTerm N hN y₀ e he a) := by
  unfold bulkFiniteGramTerm bulkFiniteTranslationStar bulkFiniteTranslation
  apply Continuous.smul (by fun_prop)
  apply Continuous.mul (NormedSpace.exp_continuous.comp (by fun_prop))
    (NormedSpace.exp_continuous.comp (by fun_prop))

lemma bulkLimitGramTerm_continuous (y₀ e : ℝ) (he : 0 < e) (a : ℝ) :
    Continuous (bulkLimitGramTerm y₀ e he a) := by
  unfold bulkLimitGramTerm bulkLimitTranslationStar bulkLimitTranslation
  apply Continuous.smul (by fun_prop)
  apply Continuous.mul (NormedSpace.exp_continuous.comp (by fun_prop))
    (NormedSpace.exp_continuous.comp (by fun_prop))

lemma bulkFiniteGramTerm_norm (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (a u : ℝ) (hu : 0 ≤ u) :
    ‖bulkFiniteGramTerm N hN y₀ e he a u‖ ≤ Real.exp (2*(Real.sqrt e-a)*u-u^2/N) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro f
  unfold bulkFiniteGramTerm
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_pos _).le]
  have h1 := bulkFiniteTranslationStar_bound N hN y₀ e he u (bulkFiniteTranslation N hN y₀ e he u f)
  have h2 := bulkFiniteTranslation_bound N hN y₀ e he u f
  calc
    _ ≤ Real.exp (-2*a*u-u^2/N) * (Real.exp (|u| * Real.sqrt e) *
          (Real.exp (|u| * Real.sqrt e) * ‖f‖)) :=
      mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))
        (Real.exp_pos _).le
    _ = _ := by
      rw [abs_of_nonneg hu,←mul_assoc,←mul_assoc,← Real.exp_add,← Real.exp_add]
      congr 2
      ring

lemma bulkFiniteGramTerm_integrable (N : ℝ) (hN : 0 < N) (y₀ e : ℝ) (he : 0 < e) (a : ℝ) :
    IntegrableOn (bulkFiniteGramTerm N hN y₀ e he a) (Ioi 0) := by
  let C := 2*(Real.sqrt e-a)^2*N
  have hi : Integrable (fun u : ℝ => Real.exp C * Real.exp (-(1/(2*N))*u^2)) :=
    (integrable_exp_neg_mul_sq (b := 1/(2*N)) (by positivity)).const_mul _
  apply Integrable.mono hi.integrableOn
    (bulkFiniteGramTerm_continuous N hN y₀ e he a).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  apply (bulkFiniteGramTerm_norm N hN y₀ e he a u (le_of_lt hu)).trans
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← Real.exp_add]
  apply Real.exp_le_exp.mpr
  apply le_of_mul_le_mul_left (a := 2*N) _ (by positivity)
  unfold C
  field_simp [hN.ne']
  nlinarith [sq_nonneg (u-2*(Real.sqrt e-a)*N)]

lemma bulkFiniteGramTerm_tendsto (y₀ e : ℝ) (he : 0 < e) (a u : ℝ) (f : BulkL2) :
    Tendsto (fun n => bulkFiniteGramTerm (bulkN n) (bulkN_pos n) y₀ e he a u f) atTop
      (𝓝 (bulkLimitGramTerm y₀ e he a u f)) := by
  let T := fun n => bulkFiniteTranslationStar (bulkN n) (bulkN_pos n) y₀ e he u
  let U := bulkLimitTranslationStar y₀ e he u
  let v := fun n => bulkFiniteTranslation (bulkN n) (bulkN_pos n) y₀ e he u f
  let z := bulkLimitTranslation y₀ e he u f
  let C := Real.exp (|u| * Real.sqrt e)
  have hv : Tendsto v atTop (𝓝 z) := bulk_actual_translation_strong y₀ e he u f
  have hh : Tendsto (fun n => T n (v n-z)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => bulkFiniteTranslationStar_bound _ _ _ _ _ _ _)
    simpa using ((hv.sub (tendsto_const_nhds (x := z))).norm).const_mul C
  have hh' : Tendsto (fun n => T n (v n)) atTop (𝓝 (U z)) := by
    have hh₂ : Tendsto (fun n => T n z) atTop (𝓝 (U z)) := bulk_actual_translationStar_strong y₀ e he u z
    simpa [map_sub] using hh.add hh₂
  have hi : Tendsto (fun n : ℕ => (bulkN n)⁻¹) atTop (𝓝 0) := by
    unfold bulkN
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hw : Tendsto (fun n : ℕ => Real.exp (-2*a*u-u^2/(bulkN n))) atTop (𝓝 (Real.exp (-2*a*u))) := by
    simp_rw [div_eq_mul_inv]
    simpa using (tendsto_const_nhds.sub (hi.const_mul (u^2))).rexp
  exact hw.smul hh'

lemma bulkLimitGramTerm_apply_bound (y₀ e : ℝ) (he : 0 < e) (a u : ℝ) (hu : 0 ≤ u) (f : BulkL2) :
    ‖bulkLimitGramTerm y₀ e he a u f‖ ≤ Real.exp (2*(Real.sqrt e-a)*u) * ‖f‖ := by
  apply le_of_tendsto (bulkFiniteGramTerm_tendsto y₀ e he a u f).norm
  filter_upwards [] with n
  refine ((bulkFiniteGramTerm (bulkN n) (bulkN_pos n) y₀ e he a u).le_opNorm f).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (bulkFiniteGramTerm_norm _ _ _ _ _ _ _ hu).trans (Real.exp_le_exp.mpr (by
    have hh : 0 ≤ u^2/bulkN n := div_nonneg (sq_nonneg _) (bulkN_pos n).le
    linarith))

lemma bulkLimitGramTerm_integrable (y₀ e : ℝ) (he : 0 < e) (a : ℝ) (ha : Real.sqrt e < a) :
    IntegrableOn (bulkLimitGramTerm y₀ e he a) (Ioi 0) := by
  have hi := integrableOn_exp_mul_Ioi (a := 2*(Real.sqrt e-a)) (by linarith) 0
  apply Integrable.mono hi (bulkLimitGramTerm_continuous y₀ e he a).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
  exact ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    (bulkLimitGramTerm_apply_bound y₀ e he a u (le_of_lt hu))

theorem bulk_actual_gram_strong_supercritical (y₀ e : ℝ) (he : 0 < e) (a : ℝ) (ha : Real.sqrt e < a)
    (f : BulkL2) :
    Tendsto (fun n => bulkFiniteGram (bulkN n) (bulkN_pos n) y₀ e he a f) atTop
      (𝓝 (bulkLimitGram y₀ e he a f)) := by
  have hi := integrableOn_exp_mul_Ioi (a := 2*(Real.sqrt e-a)) (by linarith) 0
  have HD : Tendsto (fun n => ∫ u in Ioi 0, bulkFiniteGramTerm (bulkN n) (bulkN_pos n) y₀ e he a u f)
      atTop (𝓝 (∫ u in Ioi 0, bulkLimitGramTerm y₀ e he a u f)) := by
    apply tendsto_integral_of_dominated_convergence (fun u => Real.exp (2*(Real.sqrt e-a)*u)*‖f‖)
    · intro n
      exact ((bulkFiniteGramTerm_continuous _ _ _ _ _ _).clm_apply continuous_const).aestronglyMeasurable
    · exact hi.mul_const _
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      refine ((bulkFiniteGramTerm _ _ _ _ _ _ _).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right
          ((bulkFiniteGramTerm_norm _ _ _ _ _ _ _ (le_of_lt hu)).trans (Real.exp_le_exp.mpr (by
            have hh : 0 ≤ u^2/bulkN n := div_nonneg (sq_nonneg _) (bulkN_pos n).le
            linarith))) (norm_nonneg _))
    · exact Eventually.of_forall (fun u => bulkFiniteGramTerm_tendsto y₀ e he a u f)
  have hh (n : ℕ) : bulkFiniteGram (bulkN n) (bulkN_pos n) y₀ e he a f =
      ∫ u in Ioi 0, bulkFiniteGramTerm (bulkN n) (bulkN_pos n) y₀ e he a u f :=
    ContinuousLinearMap.integral_apply (bulkFiniteGramTerm_integrable _ _ _ _ _ _) f
  simp_rw [hh]
  rw [bulkLimitGram,ContinuousLinearMap.integral_apply (bulkLimitGramTerm_integrable _ _ _ _ ha) f]
  exact HD

#print axioms bulk_actual_gram_strong_supercritical

end
end GinibreWall
