import GinibreBulkGramPositive

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace ComplexConjugate Real

namespace GinibreWall
noncomputable section

lemma bulkCoercive_lower (A : BulkEnd) (c : ℝ)
    (h : ∀ x, c * ‖x‖^2 ≤ RCLike.re ⟪x,A x⟫_ℂ) (x : BulkL2) :
    c * ‖x‖ ≤ ‖A x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · apply le_of_mul_le_mul_left (a := ‖x‖) _ (norm_pos_iff.mpr hx)
    have hC : RCLike.re ⟪x,A x⟫_ℂ ≤ ‖x‖*‖A x‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    nlinarith [h x]

lemma bulkCoercive_isUnit (A : BulkEnd) (c : ℝ) (hc : 0 < c)
    (h : ∀ x, c * ‖x‖^2 ≤ RCLike.re ⟪x,A x⟫_ℂ) : IsUnit A := by
  have ha : AntilipschitzWith (c⁻¹.toNNReal) A := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro x
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), ← inv_mul_le_iff₀ (inv_pos.mpr hc)]
    simpa using bulkCoercive_lower A c h x
  have hclosed : IsClosed (LinearMap.range A.toLinearMap : Set BulkL2) := ha.isClosed_range A.uniformContinuous
  letI := hclosed.completeSpace_coe
  have htop : LinearMap.range A.toLinearMap = ⊤ := by
    rw [← (LinearMap.range A.toLinearMap).orthogonal_orthogonal,Submodule.eq_top_iff']
    intro v w hw
    have hw0 : ⟪A w,w⟫_ℂ = 0 := hw _ ⟨w,rfl⟩
    have hw1 : ⟪w,A w⟫_ℂ = 0 := by rw [← inner_conj_symm,hw0,map_zero]
    have hle := h w
    rw [hw1,RCLike.zero_re] at hle
    have hw2 : ‖w‖ = 0 := by
      by_contra hn
      exact (mul_pos hc (sq_pos_of_ne_zero hn)).not_le hle
    have hw3 : w = 0 := norm_eq_zero.mp hw2
    simp [hw3]
  have hker : LinearMap.ker A.toLinearMap = ⊥ := LinearMap.ker_eq_bot.2 ha.injective
  let E := ContinuousLinearEquiv.ofBijective A hker htop
  refine ⟨⟨A,E.symm.toContinuousLinearMap,?_ , ?_⟩, rfl⟩
  · apply ContinuousLinearMap.ext
    intro x
    exact E.apply_symm_apply x
  · apply ContinuousLinearMap.ext
    intro x
    exact E.symm_apply_apply x

lemma bulkCoercive_inverse_bound (A : BulkEnd) (c : ℝ) (hc : 0 < c)
    (h : ∀ x, c * ‖x‖^2 ≤ RCLike.re ⟪x,A x⟫_ℂ) (x : BulkL2) :
    ‖Ring.inverse A x‖ ≤ c⁻¹ * ‖x‖ := by
  have hU := bulkCoercive_isUnit A c hc h
  have h1 : A (Ring.inverse A x) = x := by
    rw [← ContinuousLinearMap.mul_apply,Ring.mul_inverse_cancel A hU,ContinuousLinearMap.one_apply]
  rw [le_inv_mul_iff₀ hc]
  exact (bulkCoercive_lower A c h (Ring.inverse A x)).trans_eq (congrArg norm h1)

theorem bulkCoercive_inverse_strong (T : ℕ → BulkEnd) (U : BulkEnd) (c : ℝ) (hc : 0 < c)
    (hT : ∀ n x, c * ‖x‖^2 ≤ RCLike.re ⟪x,T n x⟫_ℂ)
    (hU : ∀ x, c * ‖x‖^2 ≤ RCLike.re ⟪x,U x⟫_ℂ)
    (h : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (U x))) (f : BulkL2) :
    Tendsto (fun n => Ring.inverse (T n) f) atTop (𝓝 (Ring.inverse U f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let v := Ring.inverse U f
  have hU' := bulkCoercive_isUnit U c hc hU
  have hv : U v = f := by
    change U (Ring.inverse U f) = f
    rw [← ContinuousLinearMap.mul_apply,Ring.mul_inverse_cancel U hU',ContinuousLinearMap.one_apply]
  have hd (n : ℕ) : Ring.inverse (T n) f - v = Ring.inverse (T n) (U v - T n v) := by
    have hT' := bulkCoercive_isUnit (T n) c hc (hT n)
    rw [map_sub,hv,← ContinuousLinearMap.mul_apply,Ring.inverse_mul_cancel (T n) hT',
      ContinuousLinearMap.one_apply]
  have ht : Tendsto (fun n => c⁻¹ * ‖U v - T n v‖) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := U v)).sub (h v)).norm).const_mul c⁻¹
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro n
  rw [hd]
  exact bulkCoercive_inverse_bound (T n) c hc (hT n) _

theorem bulk_actual_gram_inverse_supercritical (y₀ e : ℝ) (he : 0 < e) (a : ℝ) (ha : Real.sqrt e < a)
    (f : BulkL2) :
    Tendsto (fun n => Ring.inverse (bulkFiniteGram (bulkN n) (bulkN_pos n) y₀ e he a) f) atTop
      (𝓝 (Ring.inverse (bulkLimitGram y₀ e he a) f)) := by
  let c := bulkPositiveBound a e
  have hc : 0 < c := Real.exp_pos _
  let T := fun n => bulkFiniteGram (bulkN n) (bulkN_pos n) y₀ e he a
  let U := bulkLimitGram y₀ e he a
  have hT : ∀ n x, c * ‖x‖^2 ≤ RCLike.re ⟪x,T n x⟫_ℂ := by
    intro n x
    apply bulkFiniteGram_coercive _ _ _ _ he
    unfold bulkN
    have hh : 0 ≤ (n:ℝ) := by positivity
    linarith
  have h := bulk_actual_gram_strong_supercritical y₀ e he a ha
  have hU (x : BulkL2) : c * ‖x‖^2 ≤ RCLike.re ⟪x,U x⟫_ℂ := by
    have ht := ((RCLike.reCLM (K := ℂ)).continuous.tendsto _).comp
      (((innerSL ℂ x).continuous.tendsto _).comp (h x))
    exact ge_of_tendsto ht (Eventually.of_forall (fun n => hT n x))
  exact bulkCoercive_inverse_strong T U c hc hT hU h f

#print axioms bulk_actual_gram_inverse_supercritical

end
end GinibreWall
