import TFIMVectorCutoffUniqueness
namespace SignedTFIM
open MeasureTheory Filter
open scoped Topology ContDiff
variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I] [Fintype J]

noncomputable def unitCutoffBump (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContDiffBump (0 : E) := ⟨1,2,by norm_num,by norm_num⟩
noncomputable def largeCutoff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] (n : ℕ) (x : E) : ℝ := unitCutoffBump E (((n:ℝ)+1)⁻¹ • x)

omit [MeasurableSpace E] [BorelSpace E] in
theorem largeCutoff_smooth (n : ℕ) : ContDiff ℝ (2:WithTop ℕ∞) (largeCutoff E n) :=
  (unitCutoffBump E).contDiff.comp (contDiff_id.const_smul ((n:ℝ)+1)⁻¹)

omit [MeasurableSpace E] [BorelSpace E] in
theorem largeCutoff_upper (n : ℕ) (x : E) : |largeCutoff E n x| ≤ 1 := by
  unfold largeCutoff
  rw [abs_of_nonneg (ContDiffBump.nonneg _)]
  exact ContDiffBump.le_one _

omit [MeasurableSpace E] [BorelSpace E] in
theorem largeCutoff_eventually_one (x : E) : ∀ᶠ n in atTop, largeCutoff E n x=1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
  refine eventually_atTop.2 ⟨N,fun n hn => ?_⟩
  apply ContDiffBump.one_of_mem_closedBall
  change dist (((n:ℝ)+1)⁻¹ • x) 0 ≤ 1
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h₁ : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  rw [inv_mul_eq_div]
  exact (div_le_one₀ (by positivity)).2 (by linarith)

omit [MeasurableSpace E] [BorelSpace E] in
theorem largeCutoff_support_subset (n : ℕ) :
    tsupport (largeCutoff E n) ⊆ Metric.closedBall 0 (2*((n:ℝ)+1)) := by
  unfold tsupport
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have H : ((n:ℝ)+1)⁻¹ • x ∈ Function.support (unitCutoffBump E) := hx
  rw [ContDiffBump.support_eq] at H
  change dist (((n:ℝ)+1)⁻¹ • x) 0 < 2 at H
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_eq_div] at H
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (div_lt_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+1)).1 H |>.le

omit [MeasurableSpace E] [BorelSpace E] in
theorem largeCutoff_compact (n : ℕ) : HasCompactSupport (largeCutoff E n) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (largeCutoff_support_subset n)

omit [MeasurableSpace E] [BorelSpace E] in
theorem largeCutoff_dirD (n : ℕ) (v x : E) :
    dirD v (largeCutoff E n) x = ((n:ℝ)+1)⁻¹ *
      dirD v (unitCutoffBump E) (((n:ℝ)+1)⁻¹ • x) := by
  let r : ℝ := ((n:ℝ)+1)⁻¹
  have H : ContDiff ℝ 1 (unitCutoffBump E : E → ℝ) := (unitCutoffBump E).contDiff
  have h1 := ((H.differentiable le_rfl (r • x)).hasFDerivAt).comp x
    ((hasFDerivAt_id x).const_smul r)
  change (fderiv ℝ ((unitCutoffBump E : E → ℝ) ∘ fun y => r • y) x) v = _
  rw [h1.fderiv]
  simp [dirD,r]

omit [MeasurableSpace E] [BorelSpace E] in
omit [MeasurableSpace E] [BorelSpace E] in
theorem largeCutoff_dirD_bound (b : I → E) :
    ∃ D ≥ (0:ℝ), ∀ n i x, |dirD (b i) (largeCutoff E n) x| ≤ D/((n:ℝ)+1) := by
  have H : ContDiff ℝ 1 (unitCutoffBump E : E → ℝ) := (unitCutoffBump E).contDiff
  have h (i : I) := compact_support_sq_bounded (dirD (b i) (unitCutoffBump E))
    ((dirD_contDiff _ _ H (m := 0) (by norm_num)).continuous)
    ((unitCutoffBump E).hasCompactSupport.fderiv_apply ℝ (b i))
  choose C hC hB using h
  let D := ∑ i, Real.sqrt (C i)
  refine ⟨D,Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _),fun n i x => ?_⟩
  let y : E := ((n:ℝ)+1)⁻¹ • x
  have hQ : |dirD (b i) (unitCutoffBump E) y| ≤ Real.sqrt (C i) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hB i y)
  have hSi : Real.sqrt (C i) ≤ D :=
    Finset.single_le_sum (fun j _ => Real.sqrt_nonneg (C j)) (Finset.mem_univ i)
  rw [largeCutoff_dirD,abs_mul,abs_of_nonneg (by positivity),div_eq_mul_inv,mul_comm D]
  exact mul_le_mul_of_nonneg_left (hQ.trans hSi) (by positivity)

#print axioms largeCutoff_dirD_bound

/-- Actual global L² distributional uniqueness for a positive smooth matrix
Schrödinger form, with no assumed global gradient/energy-domain membership. -/
theorem matrixSchrodinger_distributional_unique
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (b : I → E) (P : J → J → E → ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hP : ∀ i j, ContDiff ℝ 1 (P i j))
    (coercive : ∀ z : J → E → ℝ, (∀ i, ContDiff ℝ 2 (z i)) →
      (∀ i, HasCompactSupport (z i)) →
      κ * (∑ i, ∫ x, (z i x)^2 ∂μ) ≤
        (∑ i, ∑ k, ∫ x, (dirD (b k) (z i) x)^2 ∂μ) +
          ∑ i, ∑ j, ∫ x, z i x*(P i j x*z j x) ∂μ)
    (u : J → E → ℝ) (um : ∀ i, Measurable (u i))
    (hu : ∀ i, LocallyIntegrable (u i) μ)
    (iU : ∀ i, Integrable (fun x => (u i x)^2) μ)
    (hDist : ∀ i (φ : E → ℝ), ContDiff ℝ 3 φ → HasCompactSupport φ →
      (∫ y, u i y * negCoordinateLap b φ y ∂μ) =
        ∫ y, (-(∑ j, P i j y*u j y))*φ y ∂μ) :
    ∀ i, u i =ᵐ[μ] 0 := by
  obtain ⟨D,hD,hdb⟩ := largeCutoff_dirD_bound b
  have hLim : Tendsto (fun n : ℕ => D/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D
  apply boundary_cutoff_exhaustion_zero μ b κ hκ u um iU (largeCutoff E)
    (fun n => (largeCutoff_smooth n).of_le (by norm_num))
      largeCutoff_eventually_one largeCutoff_upper _ hdb hLim
  intro n
  let U := Metric.ball (0:E) (3*((n:ℝ)+1))
  let a₀ (i : J) := fun x => -(∑ j, P i j x*u j x)
  let a (i : J) := U.indicator (a₀ i)
  have am₀ (i : J) : Measurable (a₀ i) :=
    (Finset.measurable_sum _ (fun j _ => (hP i j).continuous.measurable.mul (um j))).neg
  have am (i : J) : Measurable (a i) := (am₀ i).indicator Metric.isOpen_ball.measurableSet
  have hcc : IsCompact (closure U) := by
    exact (isCompact_closedBall (0:E) (3*((n:ℝ)+1))).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  have iLocal (i : J) : IntegrableOn (fun x => (a₀ i x)^2) (closure U) μ := by
    have hLocal (j : J) : MemLp (fun x => P i j x*u j x) 2 (μ.restrict (closure U)) :=
      (memLp_two_iff_integrable_sq (((hP i j).continuous.measurable.mul (um j)).aestronglyMeasurable)).2
        (compactSquare_integrable_mul_continuous μ (u j) (P i j) (um j) (hP i j).continuous (iU j) _ hcc)
    exact (memLp_two_iff_integrable_sq (am₀ i).aestronglyMeasurable).1
      ((memLp_finset_sum Finset.univ (fun j _ => hLocal j)).neg)
  have iv (i : J) : Integrable (fun x => (a i x)^2) μ := by
    have hEq : (fun x => (a i x)^2) = U.indicator (fun x => (a₀ i x)^2) := by
      funext x
      by_cases hx : x ∈ U <;> simp [a,hx]
    rw [hEq,integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    exact (iLocal i).mono_set subset_closure
  have hv (i : J) : LocallyIntegrable (a i) μ := by
    rw [locallyIntegrable_iff]
    intro s hs
    letI : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs.measure_lt_top (μ := μ)⟩
    exact ((integrable_const (1:ℝ)).add (iv i).integrableOn).mono'
      (am i).aestronglyMeasurable (Eventually.of_forall (fun x => by
        change ‖a i x‖ ≤ 1+(a i x)^2
        rw [Real.norm_eq_abs]
        nlinarith [sq_nonneg (|a i x|-1),sq_abs (a i x)]))
  have hcu : tsupport (largeCutoff E n) ⊆ U := by
    refine (largeCutoff_support_subset n).trans ?_
    apply Metric.closedBall_subset_ball
    have h : (0:ℝ)<(n:ℝ)+1 := by positivity
    linarith
  refine distributional_vector_cutoff_bound μ b P κ hP coercive u a (largeCutoff E n)
    U Metric.isOpen_ball um am hu hv iU iv ?_ ?_ (largeCutoff_smooth n) (largeCutoff_compact n) hcu
  · intro i ψ hψ hcψ hψU
    rw [hDist i ψ hψ hcψ]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ U
    · simp [a,a₀,hx]
    · rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hψU hh)),mul_zero,mul_zero]
  · intro i x hx
    simp [a,a₀,hx]

#print axioms matrixSchrodinger_distributional_unique
end SignedTFIM
