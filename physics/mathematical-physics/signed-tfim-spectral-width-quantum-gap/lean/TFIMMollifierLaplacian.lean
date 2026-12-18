import TFIMMollifierAverage
namespace SignedTFIM
open MeasureTheory
open scoped Convolution ContDiff
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I]

noncomputable def smoothByKernel (μ : Measure E) (a w : E → ℝ) : E → ℝ :=
  a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] w

omit [FiniteDimensional ℝ E] in
theorem smoothByKernel_dirD
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] (a w : E → ℝ)
    (ha : LocallyIntegrable a μ) (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) (v : E) :
    dirD v (smoothByKernel μ a w) = smoothByKernel μ a (dirD v w) := by
  funext x
  unfold dirD smoothByKernel
  rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) ha hw x).fderiv]
  rw [convolution_precompR_apply _ ha (hc.fderiv ℝ) (hw.continuous_fderiv le_rfl)]

omit [FiniteDimensional ℝ E] in
theorem smoothByKernel_dirD2
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] (a w : E → ℝ)
    (ha : LocallyIntegrable a μ) (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w) (v : E) :
    dirD v (dirD v (smoothByKernel μ a w)) = smoothByKernel μ a (dirD v (dirD v w)) := by
  rw [smoothByKernel_dirD μ a w ha (hw.of_le (by norm_num)) hc v]
  exact smoothByKernel_dirD μ a _ ha (dirD_contDiff v w hw (by norm_num)) (hc.fderiv_apply ℝ v) v

#print axioms smoothByKernel_dirD2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dirD_translateReflect
    (w : E → ℝ) (h : Differentiable ℝ w) (x v : E) :
    dirD v (fun y => w (x-y)) = fun y => -dirD v w (x-y) := by
  funext y
  have hd := (h (x-y)).hasFDerivAt.comp y ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  unfold dirD
  change fderiv ℝ (w ∘ (fun y => x-y)) y v = _
  rw [hd.fderiv]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dirD2_translateReflect
    (w : E → ℝ) (h : ContDiff ℝ 2 w) (x v : E) :
    dirD v (dirD v (fun y => w (x-y))) = fun y => dirD v (dirD v w) (x-y) := by
  rw [dirD_translateReflect w (h.differentiable (by norm_num)) x v]
  funext y
  have H := (dirD_contDiff v w h (m := 1) (by norm_num)).differentiable le_rfl
  have hd := (H (x-y)).hasFDerivAt.comp y ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  unfold dirD
  change fderiv ℝ (-(dirD v w ∘ (fun y => x-y))) y v = _
  rw [hd.neg.fderiv]
  simp
  rfl

#print axioms dirD2_translateReflect

/-- A distributional negative Laplacian turns into a pointwise negative
Laplacian under convolution wherever the translated kernel stays in the
open region of the tested equation. -/
theorem mollify_distributional_negLap
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure]
    (b : I → E) (u a w : E → ℝ) (U : Set E) (x : E)
    (hu : LocallyIntegrable u μ) (hw3 : ContDiff ℝ 3 w) (hc : HasCompactSupport w)
    (hP : ∀ φ : E → ℝ, ContDiff ℝ 3 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, u y * negCoordinateLap b φ y ∂μ) = ∫ y, a y * φ y ∂μ)
    (hU : tsupport (fun y => w (x-y)) ⊆ U) :
    negCoordinateLap b (smoothByKernel μ u w) x = smoothByKernel μ a w x := by
  let φ := fun y => w (x-y)
  have hw : ContDiff ℝ 2 w := hw3.of_le (by norm_num)
  have hφ : ContDiff ℝ 3 φ := hw3.comp (contDiff_const.sub contDiff_id)
  have hcφ : HasCompactSupport φ := by
    convert hc.comp_homeomorph ((Homeomorph.neg E).trans (Homeomorph.addLeft x)) using 1
    funext y
    simp [φ, sub_eq_add_neg]
  have hEq : negCoordinateLap b (smoothByKernel μ u w) x =
      ∫ y, u y * negCoordinateLap b φ y ∂μ := by
    unfold negCoordinateLap
    have hRef (j : I) : dirD (b j) (dirD (b j) φ) =
        fun y => dirD (b j) (dirD (b j) w) (x-y) := dirD2_translateReflect w hw x (b j)
    simp_rw [Finset.mul_sum, hRef]
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [smoothByKernel_dirD2 μ u w hu hw hc (b i)]
      simp [smoothByKernel, convolution_def, mul_neg, integral_neg]
    · intro i _
      let k := dirD (b i) (dirD (b i) w)
      have hk : HasCompactSupport k := (hc.fderiv_apply ℝ (b i)).fderiv_apply ℝ (b i)
      have hd : ContDiff ℝ 1 (dirD (b i) w) := dirD_contDiff (b i) w hw (by norm_num)
      have hkc : Continuous k := (dirD_contDiff (b i) _ hd (m := 0) (by norm_num)).continuous
      have ih := hk.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hu hkc x
      exact ih.neg.congr (by filter_upwards with y; simp [k])
  rw [hEq, hP φ hφ hcφ hU]
  rfl

#print axioms mollify_distributional_negLap

theorem smoothByKernel_eq_mollifyReal
    (μ : Measure E) [μ.IsAddHaarMeasure] (a w : E → ℝ) :
    smoothByKernel μ a w = mollifyReal μ w a := by
  funext x
  simp only [smoothByKernel, mollifyReal, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self _ μ x]
  simp [mul_comm]

theorem normedKernel_smooth_L2 (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (a : E → ℝ) (am : Measurable a)
    (ha : LocallyIntegrable a μ) (i₂ : Integrable (fun x => (a x)^2) μ)
    (φ : ContDiffBump (0 : E)) :
    ContDiff ℝ ∞ (smoothByKernel μ a (φ.normed μ)) ∧
    Integrable (fun x => (smoothByKernel μ a (φ.normed μ) x)^2) μ ∧
      (∫ x, (smoothByKernel μ a (φ.normed μ) x)^2 ∂μ) ≤ ∫ x, (a x)^2 ∂μ := by
  constructor
  · exact φ.hasCompactSupport_normed.contDiff_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) ha φ.contDiff_normed
  rw [smoothByKernel_eq_mollifyReal]
  exact mollifyReal_L2_contraction μ (φ.normed μ) a φ.nonneg_normed
    φ.continuous_normed.measurable am φ.integrable_normed i₂ φ.integral_normed

#print axioms normedKernel_smooth_L2
end SignedTFIM
