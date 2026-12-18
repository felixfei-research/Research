import TFIMLocalGradientBound
import Mathlib.Topology.MetricSpace.Thickening
namespace SignedTFIM
open MeasureTheory Filter
open scoped Topology ContDiff
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I]

noncomputable def standardMollifier (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) : ContDiffBump (0 : E) where
  rOut := 1/((n:ℝ)+1)
  rIn := (1/((n:ℝ)+1))/2
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have H : (0:ℝ)<1/((n:ℝ)+1) := by positivity
    linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem standardMollifier_outer_tendsto :
    Tendsto (fun n => (standardMollifier E n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem standardMollifier_ratio : ∀ᶠ n in atTop,
    (standardMollifier E n).rOut ≤ 2*(standardMollifier E n).rIn :=
  Eventually.of_forall (fun n => by dsimp [standardMollifier]; linarith)

theorem mollifier_support_eventually_inside (μ : Measure E) [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (c : E → ℝ) (U : Set E) (ho : IsOpen U) (hc : HasCompactSupport c)
    (hU : tsupport c ⊆ U) (φ : ℕ → ContDiffBump (0 : E))
    (hs : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ x, c x ≠ 0 → tsupport (fun y => (φ n).normed μ (x-y)) ⊆ U := by
  obtain ⟨r,hr,hR⟩ := hc.exists_cthickening_subset_open ho hU
  filter_upwards [(tendsto_order.1 hs).2 r hr] with n hn x hx
  have hxc : x ∈ tsupport c := subset_closure hx
  have H : tsupport (fun y => (φ n).normed μ (x-y)) ⊆ Metric.closedBall x (φ n).rOut := by
    unfold tsupport
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    have hw : x-y ∈ Function.support ((φ n).normed μ) := hy
    rw [ContDiffBump.support_normed_eq] at hw
    have hw' : ‖x-y‖ < (φ n).rOut := by simpa [Metric.mem_ball,dist_zero_right] using hw
    change dist y x ≤ (φ n).rOut
    rw [dist_comm, dist_eq_norm]
    exact hw'.le
  exact H.trans ((Metric.closedBall_subset_closedBall hn.le).trans
    ((Metric.closedBall_subset_cthickening hxc r).trans hR))

#print axioms mollifier_support_eventually_inside

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem compact_support_sq_bounded (f : E → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ C ≥ (0:ℝ), ∀ x, (f x)^2 ≤ C := by
  obtain ⟨C,hC⟩ := hc.bddAbove_image (hf.pow 2).continuousOn
  refine ⟨max 0 C,le_max_left .., fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC ⟨x,hx,rfl⟩).trans (le_max_right ..)
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_pow (by norm_num : (2:ℕ)≠0)]
    exact le_max_left ..

theorem local_standard_mollified_gradient_sq_Cauchy
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (b : I → E) (u a c : E → ℝ) (U : Set E) (hOpen : IsOpen U)
    (um : Measurable u) (am : Measurable a)
    (hu : LocallyIntegrable u μ) (ha : LocallyIntegrable a μ)
    (iU : Integrable (fun x => (u x)^2) μ) (iA : Integrable (fun x => (a x)^2) μ)
    (hP : ∀ φ : E → ℝ, ContDiff ℝ 3 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, u y * negCoordinateLap b φ y ∂μ) = ∫ y, a y * φ y ∂μ)
    (hc : ContDiff ℝ 1 c) (hcc : HasCompactSupport c) (hcu : tsupport c ⊆ U)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ m ≥ N, (∑ j, ∫ x, (dirD (b j)
      (c * (smoothByKernel μ u ((standardMollifier E n).normed μ)-
        smoothByKernel μ u ((standardMollifier E m).normed μ))) x)^2 ∂μ) < ε := by
  obtain ⟨C,hC,hcB⟩ := compact_support_sq_bounded c hc.continuous hcc
  have H (j : I) := compact_support_sq_bounded (dirD (b j) c)
    ((dirD_contDiff (b j) c hc (m := 0) (by norm_num)).continuous)
    (hcc.fderiv_apply ℝ (b j))
  choose D hD hdB using H
  have hsum : 0 ≤ ∑ j, D j := Finset.sum_nonneg (fun j _ => hD j)
  have hBound (j : I) (x : E) : (dirD (b j) c x)^2 ≤ ∑ k, D k :=
    (hdB j x).trans (Finset.single_le_sum (fun k _ => hD k) (Finset.mem_univ j))
  exact local_mollified_gradient_sq_Cauchy μ b u a c U um am hu ha iU iA hP
    (standardMollifier E) 2 C (∑ j, D j) hC hsum hc hcc hcB hBound
    standardMollifier_outer_tendsto standardMollifier_ratio
    (mollifier_support_eventually_inside μ c U hOpen hcc hcu _ standardMollifier_outer_tendsto) ε hε

#print axioms local_standard_mollified_gradient_sq_Cauchy

open scoped InnerProductSpace
omit [FiniteDimensional ℝ E] in
theorem testGradLp_norm_sq (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (b : I → E) (z : compactC1 (E := E)) :
    ‖testGradLp (μ := μ) b z‖^2 = ∑ j, ∫ x, (dirD (b j) z.val x)^2 ∂μ := by
  let q := testGradLp (μ := μ) b z
  have H : ‖q‖^2 = ⟪q,q⟫_ℝ := real_inner_self_eq_norm_sq q |>.symm
  rw [H,compactGradientInnerLp]
  simp only [pow_two]
  rw [integral_finset_sum]
  intro i _
  have h := compactC1_dirD (b i) z
  exact (h.1.mul h.1).integrable_of_hasCompactSupport h.2.mul_right

omit [FiniteDimensional ℝ E] in
theorem cutoffLocalGradient_cauchy (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (b : I → E) (c : E → ℝ) (f : ℕ → E → ℝ) (z : ℕ → compactC1 (E := E))
    (hz : ∀ n, (z n).val=c*f n)
    (h : ∀ ε > (0:ℝ), ∃ N, ∀ n ≥ N, ∀ m ≥ N, (∑ j, ∫ x,
      (dirD (b j) (c*(f n-f m)) x)^2 ∂μ) < ε) :
    CauchySeq (fun n => testGradLp (μ := μ) b (z n)) := by
  apply Metric.cauchySeq_iff.2
  intro ε hε
  obtain ⟨N,hN⟩ := h (ε^2) (by positivity)
  refine ⟨N,fun n hn m hm => ?_⟩
  rw [dist_eq_norm, ← map_sub]
  have H := testGradLp_norm_sq μ b (z n-z m)
  have hval : (z n-z m).val = c*(f n-f m) := by
    change (z n).val-(z m).val=c*(f n-f m)
    rw [hz,hz,mul_sub]
  rw [hval] at H
  have hSmall := hN n hn m hm
  rw [← H] at hSmall
  exact lt_of_not_ge (fun hn => not_lt_of_ge (pow_le_pow_left₀ hε.le hn 2) hSmall)

#print axioms cutoffLocalGradient_cauchy

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem realLp_norm_sq_of_memLp (μ : Measure E) (z : E → ℝ) (hz : MemLp z 2 μ) :
    ‖hz.toLp z‖^2 = ∫ x, (z x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hz.coeFn_toLp] with x hx
  rw [hx]
  simp [pow_two]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem cutoffLocalValue_memLp (μ : Measure E)
    (c u : E → ℝ) (hc : Continuous c) (hcc : HasCompactSupport c)
    (um : Measurable u) (iU : Integrable (fun x => (u x)^2) μ) :
    MemLp (c*u) 2 μ := by
  obtain ⟨C,hC,hB⟩ := compact_support_sq_bounded c hc hcc
  apply (memLp_two_iff_integrable_sq ((hc.measurable.mul um).aestronglyMeasurable)).2
  exact (iU.const_mul C).mono'
    ((hc.measurable.mul um).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall (fun x => by
      change ‖(c x*u x)^2‖ ≤ C*(u x)^2
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
      exact mul_le_mul_of_nonneg_right (hB x) (sq_nonneg _)))

theorem cutoffLocalValue_converges (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (c u : E → ℝ) (hc : Continuous c) (hcc : HasCompactSupport c)
    (um : Measurable u) (iU : Integrable (fun x => (u x)^2) μ)
    (f : ℕ → E → ℝ) (z : ℕ → compactC1 (E := E)) (hz : ∀ n, (z n).val=c*f n)
    (hf : ∀ n, Measurable (f n)) (iF : ∀ n, Integrable (fun x => (f n x)^2) μ)
    (h : Tendsto (fun n => ∫ x, (f n x-u x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => testValueLp (μ := μ) (z n)) atTop
      (𝓝 ((cutoffLocalValue_memLp μ c u hc hcc um iU).toLp (c*u))) := by
  obtain ⟨C,hC,hB⟩ := compact_support_sq_bounded c hc hcc
  have hi n := squareDiff_integrable μ _ _ (hf n) um (iF n) iU
  let M := cutoffLocalValue_memLp μ c u hc hcc um iU
  let F n := cutoffLocalValue_memLp μ c (f n) hc hcc (hf n) (iF n)
  have hs n : ‖testValueLp (μ := μ) (z n) - M.toLp (c*u)‖^2 ≤
      C*(∫ x, (f n x-u x)^2 ∂μ) := by
    have ht : testValueLp (μ := μ) (z n) = (F n).toLp (c*f n) := by
      apply Lp.ext
      filter_upwards [(compactContinuous_memLp (μ := μ) (embedCompactTest (z n))).coeFn_toLp,
        (F n).coeFn_toLp] with x hx hy
      change ((compactContinuous_memLp (μ := μ) (embedCompactTest (z n))).toLp
        (embedCompactTest (z n)).val) x = ((F n).toLp (c*f n)) x
      rw [hx,hy]
      exact congrFun (hz n) x
    rw [ht, ← MemLp.toLp_sub, realLp_norm_sq_of_memLp, ← integral_const_mul]
    exact integral_mono ((memLp_two_iff_integrable_sq ((F n).sub M).aestronglyMeasurable).1 ((F n).sub M))
      ((hi n).const_mul C) (fun x => by
        change (c x*f n x-c x*u x)^2 ≤ C*(f n x-u x)^2
        rw [← mul_sub,mul_pow]
        exact mul_le_mul_of_nonneg_right (hB x) (sq_nonneg _))
  apply Metric.tendsto_nhds.2
  intro ε hε
  have h0 : Tendsto (fun n => C*(∫ x, (f n x-u x)^2 ∂μ)) atTop (𝓝 0) := by simpa using h.const_mul C
  filter_upwards [(tendsto_order.1 h0).2 (ε^2) (by positivity)] with n hn
  rw [dist_eq_norm]
  exact lt_of_not_ge (fun hge => not_lt_of_ge (pow_le_pow_left₀ hε.le hge 2) ((hs n).trans_lt hn))

#print axioms cutoffLocalValue_converges

/-- A scalar distribution with a locally L² negative Laplacian has a genuine
closed-domain L² gradient after any compactly supported cutoff inside the
equation region. The proof uses actual normalized mollifiers, not an
approximating-gradient premise. -/
theorem localDistributionalLap_closedGradient
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (b : I → E) (u a c : E → ℝ) (U : Set E) (hOpen : IsOpen U)
    (um : Measurable u) (am : Measurable a)
    (hu : LocallyIntegrable u μ) (ha : LocallyIntegrable a μ)
    (iU : Integrable (fun x => (u x)^2) μ) (iA : Integrable (fun x => (a x)^2) μ)
    (hP : ∀ φ : E → ℝ, ContDiff ℝ 3 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, u y * negCoordinateLap b φ y ∂μ) = ∫ y, a y * φ y ∂μ)
    (hc : ContDiff ℝ 1 c) (hcc : HasCompactSupport c) (hcu : tsupport c ⊆ U) :
    ∃ G : Lp (EuclideanSpace ℝ I) 2 μ,
      WithLp.toLp 2 ((cutoffLocalValue_memLp μ c u hc.continuous hcc um iU).toLp (c*u),G) ∈
        (LinearMap.range (scaledEnergyGraph (testValueLp (μ := μ)) (testGradLp (μ := μ) b) 1)).topologicalClosure := by
  let φ := standardMollifier E
  let f n := smoothByKernel μ u ((φ n).normed μ)
  have hf n := normedKernel_smooth_L2 μ u um hu iU (φ n)
  let z (n : ℕ) : compactC1 (E := E) :=
    ⟨c*f n,hc.mul ((hf n).1.of_le (by exact WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top))),
      hcc.mul_right⟩
  have hF := cutoffLocalValue_converges μ c u hc.continuous hcc um iU f z (fun _ => rfl)
    (fun n => (hf n).1.continuous.measurable) (fun n => (hf n).2.1)
    (smoothByKernel_L2_approximate_identity μ u um iU φ 2
      standardMollifier_outer_tendsto standardMollifier_ratio)
  have hG := cutoffLocalGradient_cauchy μ b c f z (fun _ => rfl)
    (local_standard_mollified_gradient_sq_Cauchy μ b u a c U hOpen um am hu ha iU iA hP hc hcc hcu)
  obtain ⟨G,hGt⟩ := cauchySeq_tendsto_of_complete hG
  refine ⟨G,?_⟩
  let T := scaledEnergyGraph (testValueLp (μ := μ)) (testGradLp (μ := μ) b) 1
  have hTG : Tendsto (fun n => T (z n)) atTop
    (𝓝 (WithLp.toLp 2 ((cutoffLocalValue_memLp μ c u hc.continuous hcc um iU).toLp (c*u),G))) := by
    have H := ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (hF.prodMk_nhds hGt)
    simpa [T,scaledEnergyGraph,one_smul] using H
  exact (LinearMap.range T).isClosed_topologicalClosure.mem_of_tendsto hTG
    (Eventually.of_forall (fun n => (LinearMap.range T).le_topologicalClosure ⟨z n,rfl⟩))

#print axioms localDistributionalLap_closedGradient
end SignedTFIM
