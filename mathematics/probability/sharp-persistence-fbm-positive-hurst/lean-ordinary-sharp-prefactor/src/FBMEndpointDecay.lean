import FBMTransition
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
Large-lag norm decay of the actual whitened fBM endpoint cross-correlation
operator. The bound comes from the two exact slow rows and the complete
fast diagonal. This is a prerequisite for an equivalent Gaussian endpoint
density, not the endpoint density itself.
-/

noncomputable section
set_option maxHeartbeats 600000

open Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

private theorem latent_hasSum_sq (x : LatentCoeff) :
    HasSum (fun i ↦ (x i)^2) (‖x‖^2) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  simpa only [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs] using lp.hasSum_norm hp x

private theorem endpoint_adjoint_coord (H : PositiveHurst) (s : ℝ) (i j : LatentCoordinate) :
    (endpointCross H s).adjoint (lp.single 2 i (1 : ℝ)) j = crossEntry H s i j := by
  calc
    _ = ⟪(endpointCross H s).adjoint (lp.single 2 i (1 : ℝ)), lp.single 2 j (1 : ℝ)⟫_ℝ := by
      rw [lp.inner_single_right]
      simp
    _ = ⟪lp.single 2 i (1 : ℝ), endpointCross H s (lp.single 2 j (1 : ℝ))⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = _ := endpointCross_matrix H s i j

theorem endpointCross_norm_le_square_matrix (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    ‖endpointCross H s‖ ≤
      Real.sqrt (∑' p : LatentCoordinate × LatentCoordinate, (crossEntry H s p.1 p.2)^2) := by
  let T := endpointCross H s
  let f : LatentCoordinate × LatentCoordinate → ℝ := fun p ↦ (crossEntry H s p.1 p.2)^2
  let r (i : LatentCoordinate) := T.adjoint (lp.single 2 i (1 : ℝ))
  have hf : Summable f := crossEntry_hilbertSchmidt H hs
  have hf0 : 0 ≤ f := fun _ ↦ sq_nonneg _
  have hf' := (summable_prod_of_nonneg hf0).1 hf
  have hrow (i : LatentCoordinate) : (∑' j, f (i,j)) = ‖r i‖^2 := by
    simpa only [r, T, f, endpoint_adjoint_coord] using (latent_hasSum_sq (r i)).tsum_eq
  have hr : Summable (fun i ↦ ‖r i‖^2) := by
    simpa only [hrow] using hf'.2
  have htot : (∑' i, ‖r i‖^2) = ∑' p, f p := by
    simpa only [hrow] using hf.tsum_prod.symm
  change ‖T‖ ≤ Real.sqrt (∑' p, f p)
  apply T.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt (tsum_nonneg hf0), ← htot, ← tsum_mul_right]
  rw [← (latent_hasSum_sq (T x)).tsum_eq]
  refine (latent_hasSum_sq (T x)).summable.tsum_le_tsum ?_ (hr.mul_right _)
  intro i
  have hi : (T x) i = ⟪r i, x⟫_ℝ := by
    change _ = ⟪T.adjoint (lp.single 2 i (1 : ℝ)), x⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left]
    simp
  rw [hi]
  simpa only [sq_abs, mul_pow] using
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      (abs_real_inner_le_norm (r i) x)

private def endpointTailScale (H : PositiveHurst) (s : ℝ) : ℝ :=
  Real.exp (-(1-H.h)*(s-1))

private def endpointMajor (H : PositiveHurst) :
    LatentCoordinate → LatentCoordinate → ℝ
  | .inl i, .inl j => if j = i then 1 else 0
  | .inl _, .inr _ => 0
  | .inr k, .inl j => if j = k.1 then (shiftedMixBase H k.1 k.2)^2 else 0
  | .inr k, .inr l => if l = k then (Real.exp (-fastRate H.h k.2))^2 else 0

private theorem endpointMajor_nonneg (H : PositiveHurst) (x y : LatentCoordinate) :
    0 ≤ endpointMajor H x y := by
  rcases x with i | i <;> rcases y with j | j <;> simp only [endpointMajor]
  · split_ifs <;> norm_num
  · exact le_rfl
  · split_ifs <;> positivity
  · split_ifs <;> positivity

private theorem endpointMajor_slow_hasSum (H : PositiveHurst) (i : Bool) :
    HasSum (endpointMajor H (.inl i)) 1 := by
  have h₁ : HasSum (fun j : Bool ↦ endpointMajor H (.inl i) (.inl j)) 1 :=
    hasSum_ite_eq _ _
  have h₂ : HasSum (fun j : Channel ↦ endpointMajor H (.inl i) (.inr j)) 0 :=
    hasSum_zero
  simpa only [add_zero] using HasSum.sum (f := endpointMajor H (.inl i)) h₁ h₂

private theorem endpointMajor_fast_hasSum (H : PositiveHurst) (k : Channel) :
    HasSum (endpointMajor H (.inr k))
      ((shiftedMixBase H k.1 k.2)^2 + (Real.exp (-fastRate H.h k.2))^2) := by
  have h₁ : HasSum (fun j : Bool ↦ endpointMajor H (.inr k) (.inl j)) ((shiftedMixBase H k.1 k.2)^2) :=
    hasSum_ite_eq _ _
  have h₂ : HasSum (fun j : Channel ↦ endpointMajor H (.inr k) (.inr j)) ((Real.exp (-fastRate H.h k.2))^2) :=
    hasSum_ite_eq _ _
  exact HasSum.sum (f := endpointMajor H (.inr k)) h₁ h₂

private theorem endpointMajor_summable (H : PositiveHurst) :
    Summable (fun p : LatentCoordinate × LatentCoordinate ↦ endpointMajor H p.1 p.2) := by
  refine (summable_prod_of_nonneg (fun p ↦ endpointMajor_nonneg H p.1 p.2)).2 ⟨?_, ?_⟩
  · rintro (i | k)
    · exact (endpointMajor_slow_hasSum H i).summable
    · exact (endpointMajor_fast_hasSum H k).summable
  · have hA : Summable (fun i : Bool ↦ ∑' j, endpointMajor H (.inl i) j) :=
      summable_of_finite_support (Set.toFinite _)
    have hB : Summable (fun k : Channel ↦ ∑' j, endpointMajor H (.inr k) j) := by
      simp_rw [(endpointMajor_fast_hasSum H _).tsum_eq]
      refine (summable_prod_of_nonneg (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))).2
        ⟨fun i ↦ (summable_shiftedMixBase_sq H i).add ?_, ?_⟩
      · simpa only [mul_one] using summable_fast_diagonal_sq H (s := 1) zero_lt_one
      · exact summable_of_finite_support (Set.toFinite _)
    let F : LatentCoordinate → ℝ := fun i ↦ ∑' j, endpointMajor H i j
    exact (HasSum.sum (f := F) hA.hasSum hB.hasSum).summable

private theorem a_le_slowRate (H : PositiveHurst) (i : Bool) : 1-H.h ≤ slowRate H.h i := by
  cases i <;> simp [slowRate] <;> linarith [H.hhalf]

private theorem exp_slow_le_tailScale (H : PositiveHurst) (i : Bool) {s : ℝ} (hs : 1 ≤ s) :
    Real.exp (-slowRate H.h i*s) ≤ endpointTailScale H s := by
  unfold endpointTailScale
  refine Real.exp_le_exp.mpr ?_
  calc
    _ ≤ -slowRate H.h i*(s-1) := by nlinarith only [paper_rate_slow_pos H i]
    _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg (a_le_slowRate H i)) (sub_nonneg.mpr hs)

private theorem exp_fast_le_tailScale (H : PositiveHurst) (n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    Real.exp (-fastRate H.h n*s) ≤ endpointTailScale H s * Real.exp (-fastRate H.h n) := by
  have hr : 1-H.h ≤ fastRate H.h n :=
    (a_le_slowRate H false).trans (paper_rate_gap H false n).le
  unfold endpointTailScale
  rw [← Real.exp_add, Real.exp_le_exp]
  calc
    _ = -fastRate H.h n*(s-1) - fastRate H.h n := by ring
    _ ≤ -(1-H.h)*(s-1) - fastRate H.h n :=
      sub_le_sub_right (mul_le_mul_of_nonneg_right (neg_le_neg hr) (sub_nonneg.mpr hs)) _
    _ = _ := by ring

private theorem crossEntry_sq_le_major (H : PositiveHurst) {s : ℝ} (hs : 1 ≤ s)
    (i j : LatentCoordinate) :
    (crossEntry H s i j)^2 ≤ (endpointTailScale H s)^2 * endpointMajor H i j := by
  have h0 : 0 ≤ s := zero_le_one.trans hs
  rcases i with i | k <;> rcases j with j | l
  · change (⟪aggregateU H i 0, aggregateU H j s⟫_ℝ)^2 ≤ _
    rw [aggregateU_cov H i j h0, sub_zero]
    by_cases h : j = i
    · subst j
      simp only [endpointMajor, if_true, mul_one]
      exact (sq_le_sq₀ (Real.exp_nonneg _) (Real.exp_nonneg _)).2 (exp_slow_le_tailScale H i hs)
    · simp [endpointMajor, h, Ne.symm h]
  · rcases l with ⟨j,n⟩
    change (⟪aggregateU H i 0, aggregateFast H j n s⟫_ℝ)^2 ≤ _
    simp [aggregateU_fast_zero_later H i j n h0, endpointMajor]
  · rcases k with ⟨i,n⟩
    rw [congrFun (cross_from_fast_to_slow H h0 i n) j]
    by_cases h : j = i
    · simp only [endpointMajor, h, if_true, shiftedMix, mul_pow]
      rw [mul_comm ((endpointTailScale H s)^2)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have h' := (mix_gap_le H i n h0).1
      apply (sq_le_sq₀ h' (Real.exp_nonneg _)).2
      exact (sub_le_self _ (Real.exp_nonneg _)).trans (exp_slow_le_tailScale H i hs)
    · simp [endpointMajor, h]
  · rw [congrFun (cross_from_fast_to_fast H h0 k) l]
    by_cases h : l = k
    · simp only [endpointMajor, h, if_true]
      rw [← mul_pow]
      exact (sq_le_sq₀ (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).2
        (exp_fast_le_tailScale H k.2 hs)
    · simp [endpointMajor, h]

private def endpointMajorNorm (H : PositiveHurst) : ℝ :=
  Real.sqrt (∑' p : LatentCoordinate × LatentCoordinate, endpointMajor H p.1 p.2)

private theorem endpointCross_bound_from_one (H : PositiveHurst) {s : ℝ} (hs : 1 ≤ s) :
    ‖endpointCross H s‖ ≤ endpointMajorNorm H * endpointTailScale H s := by
  have hs' : 0 < s := zero_lt_one.trans_le hs
  apply (endpointCross_norm_le_square_matrix H hs').trans
  calc
    _ ≤ Real.sqrt ((endpointTailScale H s)^2 *
        (∑' p : LatentCoordinate × LatentCoordinate, endpointMajor H p.1 p.2)) := by
      apply Real.sqrt_le_sqrt
      rw [← tsum_mul_left]
      exact (crossEntry_hilbertSchmidt H hs').tsum_le_tsum
        (fun p ↦ crossEntry_sq_le_major H hs p.1 p.2) ((endpointMajor_summable H).mul_left _)
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (show 0 ≤ endpointTailScale H s from Real.exp_nonneg _), endpointMajorNorm, mul_comm]

theorem endpointCross_tendsto_zero (H : PositiveHurst) :
    Tendsto (fun s : ℝ ↦ ‖endpointCross H s‖) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ ↦ s-1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  have h2 := h1.const_mul_atTop (sub_pos.mpr H.hone)
  have h3 : Tendsto (endpointTailScale H) atTop (𝓝 0) := by
    change Tendsto (fun s : ℝ ↦ Real.exp (-(1-H.h)*(s-1))) atTop (𝓝 0)
    have he : (fun s : ℝ ↦ Real.exp (-(1-H.h)*(s-1))) =
        (fun x : ℝ ↦ Real.exp (-x)) ∘ (fun s : ℝ ↦ (1-H.h)*(s-1)) := by
      funext s
      simp only [Function.comp_apply, neg_mul]
    rw [he]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h2
  have h4 : Tendsto (fun s ↦ endpointMajorNorm H * endpointTailScale H s) atTop (𝓝 0) := by
    simpa only [mul_zero] using h3.const_mul (endpointMajorNorm H)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hs ↦ endpointCross_bound_from_one H hs)

theorem exists_endpointCross_strict_contraction (H : PositiveHurst) :
    ∃ s : ℝ, 0 < s ∧ ‖endpointCross H s‖ < 1 := by
  have h : ∀ᶠ s : ℝ in atTop, ‖endpointCross H s‖ < 1 :=
    (endpointCross_tendsto_zero H).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨s,hs,hC⟩ := ((eventually_gt_atTop (0 : ℝ)).and h).exists
  exact ⟨s,hs,hC⟩

#print axioms endpointCross_norm_le_square_matrix
#print axioms endpointCross_tendsto_zero
#print axioms exists_endpointCross_strict_contraction

end PositiveHurstFBM
