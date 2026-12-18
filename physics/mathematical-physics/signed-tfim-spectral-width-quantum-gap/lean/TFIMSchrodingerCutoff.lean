import TFIMActualDrift
namespace SignedTFIM
open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem cutoffCaccioppoli_direction
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddHaarMeasure]
    (c u : E → ℝ) (hc : ContDiff ℝ 1 c) (hu : ContDiff ℝ 2 u)
    (hcc : HasCompactSupport c) (v : E) :
    (∫ x, (dirD v (c*u) x)^2 ∂μ) =
      (∫ x, (c x)^2*u x*(-dirD v (dirD v u) x) ∂μ) +
        ∫ x, (dirD v c x)^2*(u x)^2 ∂μ := by
  let f := (c*c)*u
  have hf : ContDiff ℝ 1 f := (hc.mul hc).mul (hu.of_le (by norm_num))
  have hfc : HasCompactSupport f := hcc.mul_right.mul_right
  have H := gibbsWeighted_energy_oneDirection μ (fun _ : E => 0) f u
    contDiff_const hf hu hfc v
  have zeroD (x : E) : dirD v (fun _ : E => 0) x = 0 := by simp [dirD]
  simp only [zeroD, zero_mul, zero_sub, gibbsWeight, neg_zero, Real.exp_zero, mul_one] at H
  have hd : ContDiff ℝ 1 (dirD v u) := dirD_contDiff v u hu (by norm_num)
  have huc : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hA : Integrable (fun x => dirD v f x * dirD v u x) μ :=
    ((dirD_contDiff v f hf (m := 0) (by norm_num)).continuous.mul hd.continuous).integrable_of_hasCompactSupport (hfc.fderiv_apply ℝ v).mul_right
  have hBc : HasCompactSupport (fun x => (dirD v c x)^2*(u x)^2) := by
    simp only [pow_two]
    exact (hcc.fderiv_apply ℝ v).mul_right.mul_right
  have hB : Integrable (fun x => (dirD v c x)^2*(u x)^2) μ :=
    (((dirD_contDiff v c hc (m := 0) (by norm_num)).continuous.pow 2).mul (hu.continuous.pow 2)).integrable_of_hasCompactSupport hBc
  have heq : (fun x => (c x)^2*u x*(-dirD v (dirD v u) x)) = fun x => f x*(-dirD v (dirD v u) x) := by
    funext x
    simp [f, pow_two]
  rw [heq,H,← integral_add hA hB]
  apply integral_congr_ae
  filter_upwards with x
  have hcd := hc.differentiable le_rfl x
  have hud := huc.differentiable le_rfl x
  rw [dirD_mul_of_diff v x c u hcd hud]
  change (dirD v c x * u x + c x * dirD v u x)^2 =
    dirD v ((c*c)*u) x * dirD v u x + (dirD v c x)^2*(u x)^2
  rw [dirD_mul_of_diff v x (c*c) u (hcd.mul hcd) hud,dirD_mul_of_diff v x c c hcd hcd]
  simp only [Pi.mul_apply]
  ring

#print axioms cutoffCaccioppoli_direction

variable {I : Type*} [Fintype I]
noncomputable def negCoordinateLap (b : I → E) (f : E → ℝ) (x : E) :=
  ∑ i, -dirD (b i) (dirD (b i) f) x

theorem cutoffCaccioppoli_sum
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddHaarMeasure]
    (b : I → E) (c u : E → ℝ) (hc : ContDiff ℝ 1 c) (hu : ContDiff ℝ 2 u)
    (hcc : HasCompactSupport c) :
    (∑ i, ∫ x, (dirD (b i) (c*u) x)^2 ∂μ) =
      (∫ x, (c x)^2*u x*negCoordinateLap b u x ∂μ) +
        ∑ i, ∫ x, (dirD (b i) c x)^2*(u x)^2 ∂μ := by
  simp_rw [cutoffCaccioppoli_direction μ c u hc hu hcc]
  rw [Finset.sum_add_distrib]
  congr 1
  unfold negCoordinateLap
  simp only [Finset.mul_sum]
  rw [integral_finset_sum]
  intro i _
  have hd : ContDiff ℝ 1 (dirD (b i) u) := dirD_contDiff (b i) u hu (by norm_num)
  have hdd : Continuous (dirD (b i) (dirD (b i) u)) :=
    (dirD_contDiff (b i) _ hd (m := 0) (by norm_num)).continuous
  have hs : HasCompactSupport (fun x => (c x)^2*u x*(-dirD (b i) (dirD (b i) u) x)) := by
    simp only [pow_two]
    exact hcc.mul_right.mul_right.mul_right
  exact (((hc.continuous.pow 2).mul hu.continuous).mul hdd.neg).integrable_of_hasCompactSupport hs

theorem caccioppoli_local_bound
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddHaarMeasure]
    (b : I → E) (c u : E → ℝ) (hc : ContDiff ℝ 1 c) (hu : ContDiff ℝ 2 u)
    (hcc : HasCompactSupport c) :
    (∑ i, ∫ x, (dirD (b i) (c*u) x)^2 ∂μ) ≤
      (∫ x, (c x)^2*((u x)^2+(negCoordinateLap b u x)^2)/2 ∂μ) +
        ∑ i, ∫ x, (dirD (b i) c x)^2*(u x)^2 ∂μ := by
  rw [cutoffCaccioppoli_sum μ b c u hc hu hcc]
  apply add_le_add_right
  have hL : Continuous (negCoordinateLap b u) := by
    unfold negCoordinateLap
    refine continuous_finset_sum _ (fun i _ => ?_)
    have hd : ContDiff ℝ 1 (dirD (b i) u) := dirD_contDiff (b i) u hu (by norm_num)
    exact (dirD_contDiff (b i) _ hd (m := 0) (by norm_num)).continuous.neg
  have hs₁ : HasCompactSupport (fun x => (c x)^2*u x*negCoordinateLap b u x) := by
    simp only [pow_two]
    exact hcc.mul_right.mul_right.mul_right
  have hs₂ : HasCompactSupport (fun x => (c x)^2*((u x)^2+(negCoordinateLap b u x)^2)/2) := by
    simp only [pow_two, div_eq_mul_inv]
    exact hcc.mul_right.mul_right.mul_right
  exact integral_mono
    ((((hc.continuous.pow 2).mul hu.continuous).mul hL).integrable_of_hasCompactSupport hs₁)
    ((((hc.continuous.pow 2).mul ((hu.continuous.pow 2).add (hL.pow 2))).div_const _).integrable_of_hasCompactSupport hs₂)
    (fun x => by nlinarith [mul_nonneg (sq_nonneg (c x)) (sq_nonneg (u x-negCoordinateLap b u x))])

#print axioms caccioppoli_local_bound
end SignedTFIM
