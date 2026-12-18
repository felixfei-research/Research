import GinibreBulkKernelBounds

open NormedSpace
open MeasureTheory Filter Set
open scoped SchwartzMap ENNReal InnerProductSpace ComplexConjugate Topology Real

namespace GinibreWall
noncomputable section

theorem bulkFiniteEval_tangential_modulus (n : ℕ) (y₀ u v w : ℝ) :
    ‖bulkFiniteEval n y₀ u w - bulkFiniteEval n y₀ u v‖ ≤
      (2*Real.exp (|u| * Real.sqrt 2))*Real.sqrt |w-v| := by
  apply bulk_norm_le_of_all_pairing _ _ (by positivity)
  intro f
  let T := bulkFiniteTranslation (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) u
  unfold bulkFiniteEval
  rw [inner_sub_left,← bulkFiniteTranslation_adjoint,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  change ‖⟪bulkRawEvaluationVector n y₀ w,T f⟫_ℂ -
    ⟪bulkRawEvaluationVector n y₀ v,T f⟫_ℂ‖ ≤ _
  rw [bulkRawEvaluationVector_apply, bulkRawEvaluationVector_apply]
  refine (bulkFiniteSchwartz_modulus n y₀ v w (T f)).trans ?_
  calc
    _ ≤ (2*(Real.exp (|u| *Real.sqrt 2)*‖f‖))*Real.sqrt |w-v| := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (bulkDefFiniteCutoff_contracts _ _ _ _ _).trans (bulkFiniteTranslation_bound _ _ _ _ _ _ _)
    _ = _ := by ring

theorem bulkFiniteEval_normal_modulus (n : ℕ) (y₀ u w v L : ℝ) (hu : |u| ≤ L) (hw : |w| ≤ L) :
    ‖bulkFiniteEval n y₀ w v - bulkFiniteEval n y₀ u v‖ ≤
      (3*Real.exp (L*Real.sqrt 2)*Real.sqrt 2)*|w-u| := by
  let R := bulkFiniteRaise (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num)
  let S : BulkEnd := Complex.I • R
  let E := bulkRawEvaluationVector n y₀ v
  let U := fun t : ℝ => bulkFiniteTranslationStar (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) t
  have hS : ‖S‖ ≤ Real.sqrt 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    simpa [S, ContinuousLinearMap.smul_apply, norm_smul] using
      bulkFiniteRaise_bound (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) x
  have hUE (t : ℝ) : U t = NormedSpace.exp ℝ (t • S) := by
    unfold U bulkFiniteTranslationStar S
    rw [NormedSpace.exp_eq_exp ℝ ℂ]
    congr 1
    exact (smul_assoc t Complex.I R)
  have hD (t : ℝ) : HasDerivAt U (U t * S) t := by
    rw [show U = (fun z : ℝ => NormedSpace.exp ℝ (z • S)) from funext hUE]
    exact hasDerivAt_exp_smul_const S t
  have hU (t : ℝ) : ‖U t‖ ≤ Real.exp (|t| * Real.sqrt 2) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
      (bulkFiniteTranslationStar_bound (bulkN n) (bulkN_pos n) y₀ 2 (by norm_num) t)
  have hLip : ‖U w - U u‖ ≤ (Real.exp (L*Real.sqrt 2)*Real.sqrt 2)*‖w-u‖ := by
    apply (convex_Icc (-L) L).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hD t).hasDerivWithinAt) _ (abs_le.mp hu) (abs_le.mp hw)
    intro t ht
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ hS (norm_nonneg _) (by positivity))
    exact (hU t).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (abs_le.mpr ht) (Real.sqrt_nonneg _)))
  have hE : ‖E‖ ≤ 3 := by
    have h0 := bulkFiniteEval_uniform n y₀ 0 v
    simpa [E, bulkFiniteEval, bulkFiniteTranslationStar, zero_smul,
      NormedSpace.exp_zero, ContinuousLinearMap.one_apply] using h0
  change ‖U w E - U u E‖ ≤ _
  rw [← ContinuousLinearMap.sub_apply]
  refine ((U w - U u).le_opNorm E).trans ?_
  rw [← Real.norm_eq_abs]
  have hh := mul_le_mul hLip hE (norm_nonneg _) (by positivity)
  exact hh.trans_eq (by ring)

theorem bulkFiniteEval_joint_limit {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    {u v : ι → ℝ} {u₀ v₀ y₀ : ℝ} (hn : Tendsto n l atTop)
    (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀)) {E : BulkL2}
    (hE : Tendsto (fun k => bulkFiniteEval k y₀ u₀ v₀) atTop (𝓝 E)) :
    Tendsto (fun i => bulkFiniteEval (n i) y₀ (u i) (v i)) l (𝓝 E) := by
  let R := |u₀| + 1
  have h0 : |u₀| ≤ R := by unfold R; linarith
  have hR : ∀ᶠ i in l, |u i| ≤ R := by
    exact (hu.abs.eventually (eventually_lt_nhds (show |u₀| < R by unfold R; linarith))).mono
      (fun _ hi => hi.le)
  have hM : Tendsto (fun i => (3*Real.exp (R*Real.sqrt 2)*Real.sqrt 2)*|u i-u₀| +
      (2*Real.exp (|u₀| *Real.sqrt 2))*Real.sqrt |v i-v₀|) l (𝓝 0) := by
    have h1 := (hu.sub (tendsto_const_nhds (x := u₀))).abs.const_mul
      (3*Real.exp (R*Real.sqrt 2)*Real.sqrt 2)
    have h2 := ((Real.continuous_sqrt.continuousAt.tendsto).comp
      (hv.sub (tendsto_const_nhds (x := v₀))).abs).const_mul
      (2*Real.exp (|u₀| *Real.sqrt 2))
    simpa using h1.add h2
  have hd : Tendsto (fun i => bulkFiniteEval (n i) y₀ (u i) (v i) -
      bulkFiniteEval (n i) y₀ u₀ v₀) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun i => norm_nonneg _)) ?_ hM
    filter_upwards [hR] with i hi
    exact (norm_sub_le_norm_sub_add_norm_sub _ (bulkFiniteEval (n i) y₀ u₀ (v i)) _).trans (add_le_add
      (bulkFiniteEval_normal_modulus (n i) y₀ u₀ (u i) (v i) R h0 hi)
      (bulkFiniteEval_tangential_modulus (n i) y₀ u₀ v₀ (v i)))
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hd.add (hE.comp hn)

#print axioms bulkFiniteEval_tangential_modulus
end
end GinibreWall
