import TFIMLocalSourceCutoff
namespace SignedTFIM
open MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem realLp_inner_integral_mul (μ : Measure E) (f g : E → ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f,hg.toLp g⟫_ℝ = ∫ x, f x*g x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy,real_inner_comm]
  rfl

theorem cutoffEnergy_local_lap_smooth
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddHaarMeasure]
    (b : I → E) (c u a : E → ℝ) (hc : ContDiff ℝ 1 c) (hu : ContDiff ℝ 2 u)
    (hcc : HasCompactSupport c) (heq : ∀ x, c x ≠ 0 → negCoordinateLap b u x = a x) :
    (∑ i, ∫ x, (dirD (b i) (c*u) x)^2 ∂μ) =
      (∫ x, (c x*u x)*(c x*a x) ∂μ) +
        ∑ i, ∫ x, (dirD (b i) c x*u x)^2 ∂μ := by
  rw [cutoffCaccioppoli_sum μ b c u hc hu hcc]
  congr 1
  · apply integral_congr_ae
    filter_upwards with x
    by_cases h : c x = 0
    · simp [h]
    · rw [heq x h]
      ring
  · apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards with x
    ring

open scoped ContDiff
theorem localDistributionalLap_cutoffEnergy
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (b : I → E) (u a c : E → ℝ) (U : Set E) (hOpen : IsOpen U)
    (um : Measurable u) (am : Measurable a)
    (hu : LocallyIntegrable u μ) (ha : LocallyIntegrable a μ)
    (iU : Integrable (fun x => (u x)^2) μ) (iA : Integrable (fun x => (a x)^2) μ)
    (hP : ∀ φ : E → ℝ, ContDiff ℝ 3 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, u y * negCoordinateLap b φ y ∂μ) = ∫ y, a y * φ y ∂μ)
    (hc : ContDiff ℝ 2 c) (hcc : HasCompactSupport c) (hcu : tsupport c ⊆ U) :
    ∃ G : Lp (EuclideanSpace ℝ I) 2 μ,
      WithLp.toLp 2 ((cutoffLocalValue_memLp μ c u hc.continuous hcc um iU).toLp (c*u),G) ∈
        (LinearMap.range (scaledEnergyGraph (testValueLp (μ := μ)) (testGradLp (μ := μ) b) 1)).topologicalClosure ∧
      ‖G‖^2 = (∫ x, (c x*u x)*(c x*a x) ∂μ) +
        ∑ j, ∫ x, (dirD (b j) c x*u x)^2 ∂μ := by
  let φ := standardMollifier E
  let f n := smoothByKernel μ u ((φ n).normed μ)
  let g n := smoothByKernel μ a ((φ n).normed μ)
  have hf n := normedKernel_smooth_L2 μ u um hu iU (φ n)
  have hg n := normedKernel_smooth_L2 μ a am ha iA (φ n)
  have hf₁ n : ContDiff ℝ 1 (f n) := (hf n).1.of_le
    (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))
  have hf₂ n : ContDiff ℝ 2 (f n) := (hf n).1.of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have hg₁ n : ContDiff ℝ 1 (g n) := (hg n).1.of_le
    (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))
  let z (n : ℕ) : compactC1 (E := E) :=
    ⟨c*f n,(hc.of_le (by norm_num)).mul (hf₁ n),hcc.mul_right⟩
  let t (n : ℕ) : compactC1 (E := E) :=
    ⟨c*g n,(hc.of_le (by norm_num)).mul (hg₁ n),hcc.mul_right⟩
  have h₀ := smoothByKernel_L2_approximate_identity μ u um iU φ 2
    standardMollifier_outer_tendsto standardMollifier_ratio
  have h₁ := smoothByKernel_L2_approximate_identity μ a am iA φ 2
    standardMollifier_outer_tendsto standardMollifier_ratio
  let Uc := (cutoffLocalValue_memLp μ c u hc.continuous hcc um iU).toLp (c*u)
  let Ac := (cutoffLocalValue_memLp μ c a hc.continuous hcc am iA).toLp (c*a)
  have hF : Tendsto (fun n => testValueLp (μ := μ) (z n)) atTop (𝓝 Uc) :=
    cutoffLocalValue_converges μ c u hc.continuous hcc um iU f z (fun _ => rfl)
      (fun n => (hf n).1.continuous.measurable) (fun n => (hf n).2.1) h₀
  have hAg : Tendsto (fun n => testValueLp (μ := μ) (t n)) atTop (𝓝 Ac) :=
    cutoffLocalValue_converges μ c a hc.continuous hcc am iA g t (fun _ => rfl)
      (fun n => (hg n).1.continuous.measurable) (fun n => (hg n).2.1) h₁
  have hG := cutoffLocalGradient_cauchy μ b c f z (fun _ => rfl)
    (local_standard_mollified_gradient_sq_Cauchy μ b u a c U hOpen um am hu ha iU iA hP
      (hc.of_le (by norm_num)) hcc hcu)
  obtain ⟨G,hGt⟩ := cauchySeq_tendsto_of_complete hG
  refine ⟨G,?_,?_⟩
  · let T := scaledEnergyGraph (testValueLp (μ := μ)) (testGradLp (μ := μ) b) 1
    have hTG : Tendsto (fun n => T (z n)) atTop (𝓝 (WithLp.toLp 2 (Uc,G))) := by
      have H := ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (hF.prodMk_nhds hGt)
      simpa [T,scaledEnergyGraph,one_smul] using H
    exact (LinearMap.range T).isClosed_topologicalClosure.mem_of_tendsto hTG
      (Eventually.of_forall (fun n => (LinearMap.range T).le_topologicalClosure ⟨z n,rfl⟩))
  · have hMain : Tendsto (fun n => ∫ x, (c x*f n x)*(c x*g n x) ∂μ) atTop
        (𝓝 (∫ x, (c x*u x)*(c x*a x) ∂μ)) := by
      have H := Filter.Tendsto.inner (𝕜 := ℝ) hF hAg
      have hEach n : ⟪testValueLp (μ := μ) (z n),testValueLp (μ := μ) (t n)⟫_ℝ =
        ∫ x, (c x*f n x)*(c x*g n x) ∂μ :=
        compactInnerLp μ (embedCompactTest (z n)) (embedCompactTest (t n))
      have hFinal : ⟪Uc,Ac⟫_ℝ = ∫ x, (c x*u x)*(c x*a x) ∂μ :=
        realLp_inner_integral_mul μ _ _ _ _
      simpa only [hEach,hFinal] using H
    have hEdge (j : I) : Tendsto (fun n => ∫ x, (dirD (b j) c x*f n x)^2 ∂μ) atTop
        (𝓝 (∫ x, (dirD (b j) c x*u x)^2 ∂μ)) := by
      let d := dirD (b j) c
      have hd : ContDiff ℝ 1 d := dirD_contDiff _ _ hc (by norm_num)
      have hdc : HasCompactSupport d := hcc.fderiv_apply ℝ (b j)
      let r (n : ℕ) : compactC1 (E := E) := ⟨d*f n,hd.mul (hf₁ n),hdc.mul_right⟩
      let Ud := (cutoffLocalValue_memLp μ d u hd.continuous hdc um iU).toLp (d*u)
      have hR : Tendsto (fun n => testValueLp (μ := μ) (r n)) atTop (𝓝 Ud) :=
        cutoffLocalValue_converges μ d u hd.continuous hdc um iU f r (fun _ => rfl)
          (fun n => (hf n).1.continuous.measurable) (fun n => (hf n).2.1) h₀
      have H := Filter.Tendsto.inner (𝕜 := ℝ) hR hR
      have hEach n : ⟪testValueLp (μ := μ) (r n),testValueLp (μ := μ) (r n)⟫_ℝ =
          ∫ x, (d x*f n x)^2 ∂μ := by
        simpa only [pow_two] using compactInnerLp μ (embedCompactTest (r n)) (embedCompactTest (r n))
      have hFinal : ⟪Ud,Ud⟫_ℝ = ∫ x, (d x*u x)^2 ∂μ := by
        simpa only [pow_two] using realLp_inner_integral_mul μ (d*u) (d*u)
          (cutoffLocalValue_memLp μ d u hd.continuous hdc um iU)
          (cutoffLocalValue_memLp μ d u hd.continuous hdc um iU)
      simpa only [hEach,hFinal,d] using H
    have hE := hMain.add (tendsto_finset_sum Finset.univ fun j _ => hEdge j)
    have hNorm := hGt.norm.pow 2
    have hAgree : ∀ᶠ n in atTop, ‖testGradLp (μ := μ) b (z n)‖^2 =
        (∫ x, (c x*f n x)*(c x*g n x) ∂μ) + ∑ j, ∫ x, (dirD (b j) c x*f n x)^2 ∂μ := by
      filter_upwards [mollifier_support_eventually_inside μ c U hOpen hcc hcu φ
        standardMollifier_outer_tendsto] with n hn
      rw [testGradLp_norm_sq]
      exact cutoffEnergy_local_lap_smooth μ b c (f n) (g n) (hc.of_le (by norm_num))
        (hf₂ n) hcc (fun x hx => mollify_distributional_negLap μ b u a _ U x hu
          ((φ n).contDiff_normed (n := (3 : ℕ∞))) (φ n).hasCompactSupport_normed hP (hn x hx))
    exact tendsto_nhds_unique hNorm (hE.congr' (hAgree.mono (fun n hn => hn.symm)))

#print axioms localDistributionalLap_cutoffEnergy

theorem localDistributionalLap_cutoffEnergy_of_localSource
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (b : I → E) (u a c : E → ℝ) (U : Set E) (hOpen : IsOpen U)
    (hBound : IsCompact (closure U)) (um : Measurable u) (am : Measurable a)
    (hu : LocallyIntegrable u μ) (iU : Integrable (fun x => (u x)^2) μ)
    (iA : IntegrableOn (fun x => (a x)^2) (closure U) μ)
    (hP : ∀ φ : E → ℝ, ContDiff ℝ 3 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, u y * negCoordinateLap b φ y ∂μ) = ∫ y, a y * φ y ∂μ)
    (hc : ContDiff ℝ 2 c) (hcc : HasCompactSupport c) (hcu : tsupport c ⊆ U) :
    ∃ G : Lp (EuclideanSpace ℝ I) 2 μ,
      WithLp.toLp 2 ((cutoffLocalValue_memLp μ c u hc.continuous hcc um iU).toLp (c*u),G) ∈
        (LinearMap.range (scaledEnergyGraph (testValueLp (μ := μ)) (testGradLp (μ := μ) b) 1)).topologicalClosure ∧
      ‖G‖^2 = (∫ x, (c x*u x)*(c x*a x) ∂μ) +
        ∑ j, ∫ x, (dirD (b j) c x*u x)^2 ∂μ := by
  let v := U.indicator a
  have hsq : (fun x => (v x)^2) = U.indicator (fun x => (a x)^2) := by
    funext x
    by_cases hx : x ∈ U <;> simp [v,hx]
  have iV : Integrable (fun x => (v x)^2) μ := by
    rw [hsq,integrable_indicator_iff hOpen.measurableSet]
    exact iA.mono_set subset_closure
  letI : IsFiniteMeasure (μ.restrict (closure U)) :=
    ⟨by simpa using hBound.measure_lt_top (μ := μ)⟩
  have iA₁ : IntegrableOn a (closure U) μ :=
    ((integrable_const (1:ℝ)).add iA).mono' am.aestronglyMeasurable
    (Eventually.of_forall (fun y => by
      change ‖a y‖ ≤ 1+(a y)^2
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|a y|-1),sq_abs (a y)]))
  have iV₁ : Integrable v μ :=
    (integrable_indicator_iff hOpen.measurableSet).2 (iA₁.mono_set subset_closure)
  have hp (φ : E → ℝ) (hφ : ContDiff ℝ 3 φ) (hcφ : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
      (∫ y, u y * negCoordinateLap b φ y ∂μ) = ∫ y, v y * φ y ∂μ := by
    rw [hP φ hφ hcφ hφU]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ U
    · simp [v,hx]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφU h)),mul_zero,mul_zero]
  obtain ⟨G,hG,eG⟩ := localDistributionalLap_cutoffEnergy μ b u v c U hOpen um
    (am.indicator hOpen.measurableSet) hu iV₁.locallyIntegrable iU iV hp hc hcc hcu
  refine ⟨G,hG,?_⟩
  rw [eG]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ U
  · simp [v,hx]
  · have hcx := image_eq_zero_of_notMem_tsupport (fun h => hx (hcu h))
    simp [hcx]

#print axioms localDistributionalLap_cutoffEnergy_of_localSource

theorem cutoffBilinear_converges
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (c d u v : E → ℝ) (hc : ContDiff ℝ 1 c) (hd : ContDiff ℝ 1 d)
    (hcc : HasCompactSupport c) (hdc : HasCompactSupport d)
    (um : Measurable u) (vm : Measurable v)
    (iU : Integrable (fun x => (u x)^2) μ) (iV : Integrable (fun x => (v x)^2) μ)
    (f g : ℕ → E → ℝ) (hf : ∀ n, ContDiff ℝ 1 (f n)) (hg : ∀ n, ContDiff ℝ 1 (g n))
    (iF : ∀ n, Integrable (fun x => (f n x)^2) μ) (iG : ∀ n, Integrable (fun x => (g n x)^2) μ)
    (hF : Tendsto (fun n => ∫ x, (f n x-u x)^2 ∂μ) atTop (𝓝 0))
    (hG : Tendsto (fun n => ∫ x, (g n x-v x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (c x*f n x)*(d x*g n x) ∂μ) atTop
      (𝓝 (∫ x, (c x*u x)*(d x*v x) ∂μ)) := by
  let s (n : ℕ) : compactC1 (E := E) := ⟨c*f n,hc.mul (hf n),hcc.mul_right⟩
  let t (n : ℕ) : compactC1 (E := E) := ⟨d*g n,hd.mul (hg n),hdc.mul_right⟩
  have hS := cutoffLocalValue_converges μ c u hc.continuous hcc um iU f s (fun _ => rfl)
    (fun n => (hf n).continuous.measurable) iF hF
  have hT := cutoffLocalValue_converges μ d v hd.continuous hdc vm iV g t (fun _ => rfl)
    (fun n => (hg n).continuous.measurable) iG hG
  have h := Filter.Tendsto.inner (𝕜 := ℝ) hS hT
  have hEach n : ⟪testValueLp (μ := μ) (s n),testValueLp (μ := μ) (t n)⟫_ℝ =
    ∫ x, (c x*f n x)*(d x*g n x) ∂μ :=
    compactInnerLp μ (embedCompactTest (s n)) (embedCompactTest (t n))
  have hEnd : ⟪(cutoffLocalValue_memLp μ c u hc.continuous hcc um iU).toLp (c*u),
    (cutoffLocalValue_memLp μ d v hd.continuous hdc vm iV).toLp (d*v)⟫_ℝ =
      ∫ x, (c x*u x)*(d x*v x) ∂μ := realLp_inner_integral_mul μ _ _ _ _
  simpa only [hEach,hEnd] using h

#print axioms cutoffBilinear_converges
end SignedTFIM
