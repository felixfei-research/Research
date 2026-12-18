import TFIMMollifierLaplacian
namespace SignedTFIM
open MeasureTheory Filter
open scoped Topology

theorem L2_contracted_ae_convergence {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (u : ℕ → E → ℝ) (v : E → ℝ)
    (um : ∀ n, Measurable (u n)) (vm : Measurable v)
    (iv : Integrable (fun x => (v x)^2) μ) (iu : ∀ n, Integrable (fun x => (u n x)^2) μ)
    (h : ∀ n, (∫ x, (u n x)^2 ∂μ) ≤ ∫ x, (v x)^2 ∂μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => ∫ x, (u n x-v x)^2 ∂μ) atTop (𝓝 0) := by
  let A := ∫ x, (v x)^2 ∂μ
  let P (n : ℕ) := ∫ x, (u n x+v x)^2 ∂μ
  let D (n : ℕ) := ∫ x, (u n x-v x)^2 ∂μ
  have ic (n : ℕ) (e : ℝ) (he : e^2=1) : Integrable (fun x => (u n x+e*v x)^2) μ := by
    apply (((iu n).add iv).const_mul 2).mono'
    · exact (((um n).add (measurable_const.mul vm)).pow_const 2).aestronglyMeasurable
    · exact Eventually.of_forall (fun x => by
        change ‖(u n x+e*v x)^2‖ ≤ 2*((u n x)^2+(v x)^2)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have HH : (e*v x)^2=(v x)^2 := by rw [mul_pow,he,one_mul]
        nlinarith [sq_nonneg (u n x-e*v x)])
  have iP n : Integrable (fun x => (u n x+v x)^2) μ := by simpa using ic n 1 (by norm_num)
  have iD n : Integrable (fun x => (u n x-v x)^2) μ := by simpa [sub_eq_add_neg] using ic n (-1) (by norm_num)
  have hsum n : D n + P n ≤ 4*A := by
    unfold D P
    rw [← integral_add (iD n) (iP n)]
    have H : (fun x => (u n x-v x)^2+(u n x+v x)^2) =
        (fun x => 2*((u n x)^2+(v x)^2)) := by funext x; ring
    rw [H,integral_const_mul,integral_add (iu n) iv]
    nlinarith [h n]
  have hA : 0 ≤ A := integral_nonneg (fun x => sq_nonneg _)
  have hLim : ENNReal.ofReal (4*A) ≤ liminf (fun n => ENNReal.ofReal (P n)) atTop := by
    have H := lintegral_liminf_le' (μ := μ) (f := fun n x => ENNReal.ofReal ((u n x+v x)^2))
      (fun n => (ENNReal.measurable_ofReal.comp (((um n).add vm).pow_const 2)).aemeasurable)
    have heq : (fun x => liminf (fun n => ENNReal.ofReal ((u n x+v x)^2)) atTop)
        =ᵐ[μ] fun x => ENNReal.ofReal (4*(v x)^2) := by
      filter_upwards [ht] with x hx
      have h₁ := (ENNReal.continuous_ofReal.tendsto _).comp ((hx.add_const (v x)).pow 2)
      convert h₁.liminf_eq using 2; ring
    rw [lintegral_congr_ae heq] at H
    have hOf (n : ℕ) : (∫⁻ x, ENNReal.ofReal ((u n x+v x)^2) ∂μ) = ENNReal.ofReal (P n) :=
      (ofReal_integral_eq_lintegral_ofReal (iP n) (Eventually.of_forall (fun _ => sq_nonneg _))).symm
    simp_rw [hOf] at H
    rw [← ofReal_integral_eq_lintegral_ofReal (iv.const_mul 4)
        (Eventually.of_forall (fun x => mul_nonneg (by norm_num : (0:ℝ)≤4) (sq_nonneg (v x)))),
      integral_const_mul] at H
    exact H
  apply Metric.tendsto_nhds.2
  intro ε hε
  by_cases hz : A=0
  · exact Eventually.of_forall (fun n => by
      have hD : 0 ≤ D n := integral_nonneg (fun _ => sq_nonneg _)
      have hP : 0 ≤ P n := integral_nonneg (fun _ => sq_nonneg _)
      have hzero : D n = 0 := by linarith [hsum n]
      change dist (D n) 0 < ε
      simpa [hzero] using hε)
  · have hh : ENNReal.ofReal (4*A-ε) < ENNReal.ofReal (4*A) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (sub_lt_self _ hε)
    filter_upwards [eventually_lt_of_lt_liminf (hh.trans_le hLim)] with n hn
    have hl : 4*A-ε < P n := lt_of_not_ge (fun hP =>
      not_lt_of_ge (ENNReal.ofReal_le_ofReal hP) hn)
    have hv : 0 ≤ D n := integral_nonneg (fun _ => sq_nonneg _)
    change dist (D n) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hv]
    linarith [hsum n]

#print axioms L2_contracted_ae_convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
open scoped ContDiff Convolution

theorem smoothByKernel_L2_approximate_identity
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (a : E → ℝ) (am : Measurable a)
    (i₂ : Integrable (fun x => (a x)^2) μ)
    (φ : ℕ → ContDiffBump (0 : E)) (K : ℝ)
    (hs : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0))
    (hr : ∀ᶠ n in atTop, (φ n).rOut ≤ K*(φ n).rIn) :
    Tendsto (fun n => ∫ x, (smoothByKernel μ a ((φ n).normed μ) x-a x)^2 ∂μ) atTop (𝓝 0) := by
  have ha : LocallyIntegrable a μ := by
    rw [locallyIntegrable_iff]
    intro s hs
    letI : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs.measure_lt_top (μ := μ)⟩
    exact ((integrable_const (1:ℝ)).add i₂.integrableOn).mono'
      am.aestronglyMeasurable (Eventually.of_forall (fun y => by
        change ‖a y‖ ≤ 1+(a y)^2
        rw [Real.norm_eq_abs]
        nlinarith [sq_nonneg (|a y|-1), sq_abs (a y)]))
  let g := fun n => smoothByKernel μ a ((φ n).normed μ)
  have H n := normedKernel_smooth_L2 μ a am ha i₂ (φ n)
  apply L2_contracted_ae_convergence μ g a (fun n => (H n).1.continuous.measurable) am i₂
      (fun n => (H n).2.1) (fun n => (H n).2.2)
  have hv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := φ) (K := K) hs hr ha
  filter_upwards [hv] with x hx
  have he (n : ℕ) : g n = ((φ n).normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] a := by
    rw [show g n = smoothByKernel μ a ((φ n).normed μ) from rfl, smoothByKernel_eq_mollifyReal]
    rfl
  simpa only [he] using hx

#print axioms smoothByKernel_L2_approximate_identity
end SignedTFIM
