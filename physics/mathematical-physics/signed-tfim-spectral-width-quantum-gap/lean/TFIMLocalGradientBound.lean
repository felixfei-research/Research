import TFIMStrongMollifier
namespace SignedTFIM
open MeasureTheory Filter
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I]

/-- Local control of the cutoff gradient by arbitrary global L² extensions of
the function and its negative Laplacian on the cutoff support. -/
theorem cutoff_grad_bound_from_local_lap
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddHaarMeasure]
    (b : I → E) (c u a : E → ℝ) (C D : ℝ) (hc : ContDiff ℝ 1 c) (hu : ContDiff ℝ 2 u)
    (hcc : HasCompactSupport c)
    (hcBound : ∀ x, (c x)^2 ≤ C) (hdBound : ∀ i x, (dirD (b i) c x)^2 ≤ D)
    (am : Measurable a) (iU : Integrable (fun x => (u x)^2) μ) (iA : Integrable (fun x => (a x)^2) μ)
    (heq : ∀ x, c x ≠ 0 → negCoordinateLap b u x=a x) :
    (∑ i, ∫ x, (dirD (b i) (c*u) x)^2 ∂μ) ≤
      (C/2+(Fintype.card I : ℝ)*D)*(∫ x, (u x)^2 ∂μ) +
      C/2*(∫ x, (a x)^2 ∂μ) := by
  refine (caccioppoli_local_bound μ b c u hc hu hcc).trans ?_
  have hEq : (fun x => (c x)^2*((u x)^2+(negCoordinateLap b u x)^2)/2) =
      fun x => (c x)^2*((u x)^2+(a x)^2)/2 := by
    funext x
    by_cases hx : c x=0
    · simp [hx]
    · rw [heq x hx]
  rw [hEq]
  have iLocal : Integrable (fun x => (c x)^2*((u x)^2+(a x)^2)/2) μ := by
    refine ((iU.add iA).const_mul (C/2)).mono' ?_ (Eventually.of_forall (fun x => ?_))
    · exact ((((hc.continuous.measurable.pow_const 2).mul
        ((hu.continuous.measurable.pow_const 2).add (am.pow_const 2))).div_const
        2).aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      change (c x)^2*((u x)^2+(a x)^2)/2 ≤ C/2*((u x)^2+(a x)^2)
      nlinarith [mul_nonneg (sub_nonneg.mpr (hcBound x))
        (add_nonneg (sq_nonneg (u x)) (sq_nonneg (a x)))]
  have hL : (∫ x, (c x)^2*((u x)^2+(a x)^2)/2 ∂μ) ≤
      C/2 * (∫ x, (u x)^2+(a x)^2 ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono iLocal ((iU.add iA).const_mul _) (fun x => by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hcBound x))
        (add_nonneg (sq_nonneg (u x)) (sq_nonneg (a x)))])
  have hR : (∑ i, ∫ x, (dirD (b i) c x)^2*(u x)^2 ∂μ) ≤
      (Fintype.card I : ℝ)* (D * ∫ x, (u x)^2 ∂μ) := by
    calc
      _ ≤ ∑ _ : I, D * ∫ x, (u x)^2 ∂μ := by
        apply Finset.sum_le_sum
        intro i _
        rw [← integral_const_mul]
        have hcd := (dirD_contDiff (b i) c hc (m := 0) (by norm_num)).continuous
        have hi : Integrable (fun x => (dirD (b i) c x)^2*(u x)^2) μ :=
          ((hcd.pow 2).mul (hu.continuous.pow 2)).integrable_of_hasCompactSupport (by
            simp only [pow_two]
            exact (hcc.fderiv_apply ℝ (b i)).mul_right.mul_right)
        exact integral_mono hi (iU.const_mul _) (fun x =>
          mul_le_mul_of_nonneg_right (hdBound i x) (sq_nonneg _))
      _ = _ := by simp
  rw [integral_add iU iA] at hL
  nlinarith [add_le_add hL hR]

#print axioms cutoff_grad_bound_from_local_lap

open scoped Topology
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem squareDiff_integrable
    (μ : Measure E) (a b : E → ℝ) (am : Measurable a) (bm : Measurable b)
    (ia : Integrable (fun x => (a x)^2) μ) (ib : Integrable (fun x => (b x)^2) μ) :
    Integrable (fun x => (a x-b x)^2) μ :=
  ((ia.add ib).const_mul 2).mono' ((am.sub bm).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      change (a x-b x)^2 ≤ 2*((a x)^2+(b x)^2)
      nlinarith [sq_nonneg (a x+b x)]))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem L2_sq_diff_eventually_pairwise
    (μ : Measure E) (u : ℕ → E → ℝ) (f : E → ℝ)
    (um : ∀ n, Measurable (u n)) (fm : Measurable f)
    (iu : ∀ n, Integrable (fun x => (u n x)^2) μ)
    (if₀ : Integrable (fun x => (f x)^2) μ)
    (h : Tendsto (fun n => ∫ x, (u n x-f x)^2 ∂μ) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ m ≥ N, (∫ x, (u n x-u m x)^2 ∂μ) < ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 h).2 (ε/4) (by positivity))
  refine ⟨N,fun n hn m hm => ?_⟩
  have iN := squareDiff_integrable μ _ _ (um n) fm (iu n) if₀
  have iM := squareDiff_integrable μ _ _ (um m) fm (iu m) if₀
  have H := integral_mono (squareDiff_integrable μ _ _ (um n) (um m) (iu n) (iu m))
    ((iN.add iM).const_mul (2:ℝ))
    (fun x => by
      change (u n x-u m x)^2 ≤ 2*((u n x-f x)^2+(u m x-f x)^2)
      nlinarith [sq_nonneg (u n x+u m x-2*f x)])
  rw [integral_const_mul] at H
  simp only [Pi.add_apply] at H
  rw [integral_add iN iM] at H
  linarith [hN n hn,hN m hm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem negCoordinateLap_sub (b : I → E) (f g : E → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    negCoordinateLap b (f-g) x = negCoordinateLap b f x-negCoordinateLap b g x := by
  unfold negCoordinateLap
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let e := b i
  have h₁ : dirD e (f-g) = dirD e f-dirD e g := by
    funext y
    exact dirD_sub_of_diff e y f g (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y)
  rw [h₁]
  change -dirD e (fun y => dirD e f y-dirD e g y) x = _
  rw [dirD_sub_of_diff _ _ _ _ ((dirD_contDiff e f hf (m := 1) (by norm_num)).differentiable le_rfl x)
    ((dirD_contDiff e g hg (m := 1) (by norm_num)).differentiable le_rfl x)]
  ring

#print axioms L2_sq_diff_eventually_pairwise

open scoped ContDiff
theorem local_mollified_gradient_sq_Cauchy
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (b : I → E) (u a c : E → ℝ) (U : Set E)
    (um : Measurable u) (am : Measurable a)
    (hu : LocallyIntegrable u μ) (ha : LocallyIntegrable a μ)
    (iU : Integrable (fun x => (u x)^2) μ) (iA : Integrable (fun x => (a x)^2) μ)
    (hP : ∀ φ : E → ℝ, ContDiff ℝ 3 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, u y * negCoordinateLap b φ y ∂μ) = ∫ y, a y * φ y ∂μ)
    (φ : ℕ → ContDiffBump (0 : E)) (K C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hc : ContDiff ℝ 1 c) (hcc : HasCompactSupport c)
    (hcB : ∀ x, (c x)^2 ≤ C) (hdB : ∀ j x, (dirD (b j) c x)^2 ≤ D)
    (hs : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0))
    (hr : ∀ᶠ n in atTop, (φ n).rOut ≤ K*(φ n).rIn)
    (hMargin : ∀ᶠ n in atTop, ∀ x, c x ≠ 0 → tsupport (fun y => (φ n).normed μ (x-y)) ⊆ U)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ m ≥ N, (∑ j, ∫ x, (dirD (b j)
      (c * (smoothByKernel μ u ((φ n).normed μ)-smoothByKernel μ u ((φ m).normed μ))) x)^2 ∂μ) < ε := by
  let f n := smoothByKernel μ u ((φ n).normed μ)
  let g n := smoothByKernel μ a ((φ n).normed μ)
  have hf n := normedKernel_smooth_L2 μ u um hu iU (φ n)
  have hg n := normedKernel_smooth_L2 μ a am ha iA (φ n)
  let W := C + (Fintype.card I : ℝ)*D+1
  have hW : 0 < W := by dsimp [W]; positivity
  let δ := ε/W
  have hδ : 0 < δ := div_pos hε hW
  obtain ⟨NU,hNU⟩ := L2_sq_diff_eventually_pairwise μ f u
    (fun n => (hf n).1.continuous.measurable) um (fun n => (hf n).2.1) iU
    (smoothByKernel_L2_approximate_identity μ u um iU φ K hs hr) δ hδ
  obtain ⟨NA,hNA⟩ := L2_sq_diff_eventually_pairwise μ g a
    (fun n => (hg n).1.continuous.measurable) am (fun n => (hg n).2.1) iA
    (smoothByKernel_L2_approximate_identity μ a am iA φ K hs hr) δ hδ
  obtain ⟨NR,hNR⟩ := eventually_atTop.1 hMargin
  refine ⟨max (max NU NA) NR, fun n hn m hm => ?_⟩
  have hnu : NU ≤ n := le_trans (le_trans (le_max_left ..) (le_max_left ..)) hn
  have hmu : NU ≤ m := le_trans (le_trans (le_max_left ..) (le_max_left ..)) hm
  have hna : NA ≤ n := le_trans (le_trans (le_max_right ..) (le_max_left ..)) hn
  have hma : NA ≤ m := le_trans (le_trans (le_max_right ..) (le_max_left ..)) hm
  have hnp : NR ≤ n := le_trans (le_max_right ..) hn
  have hmp : NR ≤ m := le_trans (le_max_right ..) hm
  have hfC (n : ℕ) : ContDiff ℝ 2 (f n) := (hf n).1.of_le (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have gfM (n : ℕ) : Measurable (f n) := (hf n).1.continuous.measurable
  have ggM (n : ℕ) : Measurable (g n) := (hg n).1.continuous.measurable
  have hloc (p : ℕ) (hp : NR ≤ p) (x : E) (hx : c x ≠ 0) :
      negCoordinateLap b (f p) x = g p x :=
    mollify_distributional_negLap μ b u a ((φ p).normed μ) U x hu
      ((φ p).contDiff_normed (n := (3 : ℕ∞))) (φ p).hasCompactSupport_normed hP
        (hNR p hp x hx)
  have H := cutoff_grad_bound_from_local_lap μ b c (f n-f m) (g n-g m) C D hc
    ((hfC n).sub (hfC m)) hcc hcB hdB ((ggM n).sub (ggM m))
    (squareDiff_integrable μ _ _ (gfM n) (gfM m) (hf n).2.1 (hf m).2.1)
    (squareDiff_integrable μ _ _ (ggM n) (ggM m) (hg n).2.1 (hg m).2.1)
    (fun x hx => by rw [negCoordinateLap_sub b _ _ (hfC n) (hfC m),hloc n hnp x hx,hloc m hmp x hx]; rfl)
  refine H.trans_lt ?_
  have HE : W*δ=ε := by dsimp [δ]; field_simp
  have hA₁ : 0 ≤ C/2+(Fintype.card I : ℝ)*D := by positivity
  have hA₂ : 0 ≤ C/2 := by positivity
  have J₁ := mul_le_mul_of_nonneg_left (hNU n hnu m hmu).le hA₁
  have J₂ := mul_le_mul_of_nonneg_left (hNA n hna m hma).le hA₂
  change (C/2+(Fintype.card I : ℝ)*D)*(∫ x, (f n x-f m x)^2 ∂μ) +
    C/2*(∫ x, (g n x-g m x)^2 ∂μ) < ε
  dsimp [W] at HE
  nlinarith [add_le_add J₁ J₂]

#print axioms local_mollified_gradient_sq_Cauchy
end SignedTFIM
