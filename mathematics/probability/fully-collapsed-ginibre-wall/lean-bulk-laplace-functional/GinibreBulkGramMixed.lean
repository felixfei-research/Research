import GinibreBulkGramStrong

open MeasureTheory Filter Set Metric
open scoped Real ENNReal Topology

namespace GinibreWall
noncomputable section

def bulkFiniteMixedGramTerm (N : ℝ) (hN : 0 < N) (y₀ e d : ℝ) (he : 0 < e) (hd : 0 < d) (a u : ℝ) : BulkEnd :=
  Real.exp (-2*a*u-u^2/N) •
    (bulkFiniteTranslationStar N hN y₀ e he u * bulkFiniteTranslation N hN y₀ d hd u)

def bulkLimitMixedGramTerm (y₀ e d : ℝ) (he : 0 < e) (hd : 0 < d) (a u : ℝ) : BulkEnd :=
  Real.exp (-2*a*u) • (bulkLimitTranslationStar y₀ e he u * bulkLimitTranslation y₀ d hd u)

def bulkFiniteMixedGram (N : ℝ) (hN : 0 < N) (y₀ e d : ℝ) (he : 0 < e) (hd : 0 < d) (a : ℝ) : BulkEnd :=
  ∫ u in Ioi 0, bulkFiniteMixedGramTerm N hN y₀ e d he hd a u

def bulkLimitMixedGram (y₀ e d : ℝ) (he : 0 < e) (hd : 0 < d) (a : ℝ) : BulkEnd :=
  ∫ u in Ioi 0, bulkLimitMixedGramTerm y₀ e d he hd a u

lemma bulkFiniteMixedGramTerm_continuous (N : ℝ) (hN : 0 < N) (y₀ e d : ℝ) (he : 0 < e) (hd : 0 < d) (a : ℝ) :
    Continuous (bulkFiniteMixedGramTerm N hN y₀ e d he hd a) := by
  unfold bulkFiniteMixedGramTerm bulkFiniteTranslationStar bulkFiniteTranslation
  apply Continuous.smul (by fun_prop)
  apply Continuous.mul (NormedSpace.exp_continuous.comp (by fun_prop))
    (NormedSpace.exp_continuous.comp (by fun_prop))

lemma bulkLimitMixedGramTerm_continuous (y₀ e d : ℝ) (he : 0 < e) (hd : 0 < d) (a : ℝ) :
    Continuous (bulkLimitMixedGramTerm y₀ e d he hd a) := by
  unfold bulkLimitMixedGramTerm bulkLimitTranslationStar bulkLimitTranslation
  apply Continuous.smul (by fun_prop)
  apply Continuous.mul (NormedSpace.exp_continuous.comp (by fun_prop))
    (NormedSpace.exp_continuous.comp (by fun_prop))

lemma bulkFiniteMixedGramTerm_norm (N : ℝ) (hN : 0 < N) (y₀ e d : ℝ) (he : 0 < e) (hd : 0 < d) (a u : ℝ) (hu : 0 ≤ u) :
    ‖bulkFiniteMixedGramTerm N hN y₀ e d he hd a u‖ ≤ Real.exp ((Real.sqrt e+Real.sqrt d-2*a)*u-u^2/N) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro f
  unfold bulkFiniteMixedGramTerm
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_pos _).le]
  have h1 := bulkFiniteTranslationStar_bound N hN y₀ e he u (bulkFiniteTranslation N hN y₀ d hd u f)
  have h2 := bulkFiniteTranslation_bound N hN y₀ d hd u f
  calc
    _ ≤ Real.exp (-2*a*u-u^2/N) * (Real.exp (|u| * Real.sqrt e) *
          (Real.exp (|u| * Real.sqrt d) * ‖f‖)) :=
      mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))
        (Real.exp_pos _).le
    _ = _ := by
      rw [abs_of_nonneg hu,←mul_assoc,←mul_assoc,← Real.exp_add,← Real.exp_add]
      congr 2
      ring

lemma bulkFiniteMixedGramTerm_integrable (N : ℝ) (hN : 0 < N) (y₀ e d : ℝ) (he : 0 < e) (hd : 0 < d) (a : ℝ) :
    IntegrableOn (bulkFiniteMixedGramTerm N hN y₀ e d he hd a) (Ioi 0) := by
  let C := (Real.sqrt e+Real.sqrt d-2*a)^2*N/2
  have hi : Integrable (fun u : ℝ => Real.exp C * Real.exp (-(1/(2*N))*u^2)) :=
    (integrable_exp_neg_mul_sq (b := 1/(2*N)) (by positivity)).const_mul _
  apply Integrable.mono hi.integrableOn
    (bulkFiniteMixedGramTerm_continuous N hN y₀ e d he hd a).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  apply (bulkFiniteMixedGramTerm_norm N hN y₀ e d he hd a u (le_of_lt hu)).trans
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← Real.exp_add]
  apply Real.exp_le_exp.mpr
  apply le_of_mul_le_mul_left (a := 2*N) _ (by positivity)
  unfold C
  field_simp [hN.ne']
  nlinarith [sq_nonneg (u-(Real.sqrt e+Real.sqrt d-2*a)*N)]

lemma bulkFiniteMixedGramTerm_tendsto (y₀ e d : ℝ) (he : 0 < e) (hd : 0 < d) (a u : ℝ) (f : BulkL2) :
    Tendsto (fun n => bulkFiniteMixedGramTerm (bulkN n) (bulkN_pos n) y₀ e d he hd a u f) atTop
      (𝓝 (bulkLimitMixedGramTerm y₀ e d he hd a u f)) := by
  let T := fun n => bulkFiniteTranslationStar (bulkN n) (bulkN_pos n) y₀ e he u
  let U := bulkLimitTranslationStar y₀ e he u
  let v := fun n => bulkFiniteTranslation (bulkN n) (bulkN_pos n) y₀ d hd u f
  let z := bulkLimitTranslation y₀ d hd u f
  let C := Real.exp (|u| * Real.sqrt e)
  have hv : Tendsto v atTop (𝓝 z) := bulk_actual_translation_strong y₀ d hd u f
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

lemma bulkLimitMixedGramTerm_apply_bound (y₀ e d : ℝ) (he : 0 < e) (hd : 0 < d) (a u : ℝ) (hu : 0 ≤ u) (f : BulkL2) :
    ‖bulkLimitMixedGramTerm y₀ e d he hd a u f‖ ≤ Real.exp ((Real.sqrt e+Real.sqrt d-2*a)*u) * ‖f‖ := by
  apply le_of_tendsto (bulkFiniteMixedGramTerm_tendsto y₀ e d he hd a u f).norm
  filter_upwards [] with n
  refine ((bulkFiniteMixedGramTerm (bulkN n) (bulkN_pos n) y₀ e d he hd a u).le_opNorm f).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (bulkFiniteMixedGramTerm_norm _ _ _ _ _ _ _ _ _ hu).trans (Real.exp_le_exp.mpr (by
    have hh : 0 ≤ u^2/bulkN n := div_nonneg (sq_nonneg _) (bulkN_pos n).le
    linarith))

lemma bulkLimitMixedGramTerm_integrable (y₀ e d : ℝ) (he : 0 < e) (hd : 0 < d) (a : ℝ) (ha : Real.sqrt e + Real.sqrt d < 2*a) :
    IntegrableOn (bulkLimitMixedGramTerm y₀ e d he hd a) (Ioi 0) := by
  have hi := integrableOn_exp_mul_Ioi (a := (Real.sqrt e+Real.sqrt d-2*a)) (by linarith) 0
  apply Integrable.mono hi (bulkLimitMixedGramTerm_continuous y₀ e d he hd a).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
  exact ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    (bulkLimitMixedGramTerm_apply_bound y₀ e d he hd a u (le_of_lt hu))

theorem bulk_actual_mixed_gram_strong (y₀ e d : ℝ) (he : 0 < e) (hd : 0 < d) (a : ℝ) (ha : Real.sqrt e + Real.sqrt d < 2*a)
    (f : BulkL2) :
    Tendsto (fun n => bulkFiniteMixedGram (bulkN n) (bulkN_pos n) y₀ e d he hd a f) atTop
      (𝓝 (bulkLimitMixedGram y₀ e d he hd a f)) := by
  have hi := integrableOn_exp_mul_Ioi (a := (Real.sqrt e+Real.sqrt d-2*a)) (by linarith) 0
  have HD : Tendsto (fun n => ∫ u in Ioi 0, bulkFiniteMixedGramTerm (bulkN n) (bulkN_pos n) y₀ e d he hd a u f)
      atTop (𝓝 (∫ u in Ioi 0, bulkLimitMixedGramTerm y₀ e d he hd a u f)) := by
    apply tendsto_integral_of_dominated_convergence (fun u => Real.exp ((Real.sqrt e+Real.sqrt d-2*a)*u)*‖f‖)
    · intro n
      exact ((bulkFiniteMixedGramTerm_continuous _ _ _ _ _ _ _ _).clm_apply continuous_const).aestronglyMeasurable
    · exact hi.mul_const _
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      refine ((bulkFiniteMixedGramTerm _ _ _ _ _ _ _ _ _).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right
          ((bulkFiniteMixedGramTerm_norm _ _ _ _ _ _ _ _ _ (le_of_lt hu)).trans (Real.exp_le_exp.mpr (by
            have hh : 0 ≤ u^2/bulkN n := div_nonneg (sq_nonneg _) (bulkN_pos n).le
            linarith))) (norm_nonneg _))
    · exact Eventually.of_forall (fun u => bulkFiniteMixedGramTerm_tendsto y₀ e d he hd a u f)
  have hh (n : ℕ) : bulkFiniteMixedGram (bulkN n) (bulkN_pos n) y₀ e d he hd a f =
      ∫ u in Ioi 0, bulkFiniteMixedGramTerm (bulkN n) (bulkN_pos n) y₀ e d he hd a u f :=
    ContinuousLinearMap.integral_apply (bulkFiniteMixedGramTerm_integrable _ _ _ _ _ _ _ _) f
  simp_rw [hh]
  rw [bulkLimitMixedGram,ContinuousLinearMap.integral_apply (bulkLimitMixedGramTerm_integrable _ _ _ _ _ _ ha) f]
  exact HD

#print axioms bulk_actual_mixed_gram_strong

end
end GinibreWall
