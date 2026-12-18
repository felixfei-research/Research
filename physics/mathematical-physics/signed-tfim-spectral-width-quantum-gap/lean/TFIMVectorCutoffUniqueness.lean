import TFIMClosedCutoffEnergy
namespace SignedTFIM
open MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace
variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I] [Fintype J]

/-- A homogeneous distributional matrix Schrödinger equation inherits the global
coercive bound as a local boundary-only estimate. Here `coercive` is the
ordinary smooth quadratic-form estimate, not a uniqueness assumption. -/
theorem distributional_vector_cutoff_bound
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (b : I → E) (P : J → J → E → ℝ) (κ : ℝ)
    (hP : ∀ i j, ContDiff ℝ 1 (P i j))
    (coercive : ∀ z : J → E → ℝ, (∀ i, ContDiff ℝ 2 (z i)) →
      (∀ i, HasCompactSupport (z i)) →
      κ * (∑ i, ∫ x, (z i x)^2 ∂μ) ≤
        (∑ i, ∑ k, ∫ x, (dirD (b k) (z i) x)^2 ∂μ) +
          ∑ i, ∑ j, ∫ x, z i x*(P i j x*z j x) ∂μ)
    (u a : J → E → ℝ) (c : E → ℝ) (U : Set E) (hOpen : IsOpen U)
    (um : ∀ i, Measurable (u i)) (am : ∀ i, Measurable (a i))
    (hu : ∀ i, LocallyIntegrable (u i) μ) (ha : ∀ i, LocallyIntegrable (a i) μ)
    (iU : ∀ i, Integrable (fun x => (u i x)^2) μ)
    (iA : ∀ i, Integrable (fun x => (a i x)^2) μ)
    (hDist : ∀ i (φ : E → ℝ), ContDiff ℝ 3 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, u i y * negCoordinateLap b φ y ∂μ) = ∫ y, a i y * φ y ∂μ)
    (hSource : ∀ i x, x ∈ U → a i x = -∑ j, P i j x*u j x)
    (hc : ContDiff ℝ 2 c) (hcc : HasCompactSupport c) (hcu : tsupport c ⊆ U) :
    κ * (∑ i, ∫ x, (c x*u i x)^2 ∂μ) ≤
      ∑ i, ∑ k, ∫ x, (dirD (b k) c x*u i x)^2 ∂μ := by
  let φ := standardMollifier E
  let f i n := smoothByKernel μ (u i) ((φ n).normed μ)
  let g i n := smoothByKernel μ (a i) ((φ n).normed μ)
  have hf i n := normedKernel_smooth_L2 μ (u i) (um i) (hu i) (iU i) (φ n)
  have hg i n := normedKernel_smooth_L2 μ (a i) (am i) (ha i) (iA i) (φ n)
  have hf₁ i n : ContDiff ℝ 1 (f i n) := (hf i n).1.of_le
    (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))
  have hg₁ i n : ContDiff ℝ 1 (g i n) := (hg i n).1.of_le
    (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))
  have hf₂ i n : ContDiff ℝ 2 (f i n) := (hf i n).1.of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have huL i := smoothByKernel_L2_approximate_identity μ (u i) (um i) (iU i) φ 2
    standardMollifier_outer_tendsto standardMollifier_ratio
  have haL i := smoothByKernel_L2_approximate_identity μ (a i) (am i) (iA i) φ 2
    standardMollifier_outer_tendsto standardMollifier_ratio
  have hc₁ : ContDiff ℝ 1 c := hc.of_le (by norm_num)
  have hNorm i : Tendsto (fun n => ∫ x, (c x*f i n x)^2 ∂μ) atTop
      (𝓝 (∫ x, (c x*u i x)^2 ∂μ)) := by
    simpa only [pow_two] using cutoffBilinear_converges μ c c (u i) (u i) hc₁ hc₁
      hcc hcc (um i) (um i) (iU i) (iU i) (f i) (f i) (hf₁ i) (hf₁ i)
      (fun n => (hf i n).2.1) (fun n => (hf i n).2.1) (huL i) (huL i)
  have hS i := cutoffBilinear_converges μ c c (u i) (a i) hc₁ hc₁ hcc hcc
    (um i) (am i) (iU i) (iA i) (f i) (g i) (hf₁ i) (hg₁ i)
    (fun n => (hf i n).2.1) (fun n => (hg i n).2.1) (huL i) (haL i)
  have hEdge (i : J) (k : I) : Tendsto (fun n => ∫ x, (dirD (b k) c x*f i n x)^2 ∂μ) atTop
      (𝓝 (∫ x, (dirD (b k) c x*u i x)^2 ∂μ)) := by
    let d := dirD (b k) c
    have hd : ContDiff ℝ 1 d := dirD_contDiff _ _ hc (by norm_num)
    have hdc : HasCompactSupport d := hcc.fderiv_apply ℝ (b k)
    simpa only [pow_two,d] using cutoffBilinear_converges μ d d (u i) (u i) hd hd
      hdc hdc (um i) (um i) (iU i) (iU i) (f i) (f i) (hf₁ i) (hf₁ i)
      (fun n => (hf i n).2.1) (fun n => (hf i n).2.1) (huL i) (huL i)
  have hPot (i j : J) : Tendsto (fun n => ∫ x, (c x*f i n x)*(P i j x*(c x*f j n x)) ∂μ) atTop
      (𝓝 (∫ x, (c x*u i x)*(P i j x*(c x*u j x)) ∂μ)) := by
    simpa only [Pi.mul_apply,mul_assoc] using cutoffBilinear_converges μ c (P i j*c)
      (u i) (u j) hc₁ ((hP i j).mul hc₁) hcc hcc.mul_left
      (um i) (um j) (iU i) (iU j) (f i) (f j) (hf₁ i) (hf₁ j)
      (fun n => (hf i n).2.1) (fun n => (hf j n).2.1) (huL i) (huL j)
  have hLeft := (tendsto_finset_sum Finset.univ fun i _ => hNorm i).const_mul κ
  have hRight := ((tendsto_finset_sum Finset.univ fun i _ => hS i).add
    (tendsto_finset_sum Finset.univ fun i _ => tendsto_finset_sum Finset.univ fun k _ => hEdge i k)).add
    (tendsto_finset_sum Finset.univ fun i _ => tendsto_finset_sum Finset.univ fun j _ => hPot i j)
  have hLim := le_of_tendsto_of_tendsto hLeft hRight (by
    filter_upwards [mollifier_support_eventually_inside μ c U hOpen hcc hcu φ
      standardMollifier_outer_tendsto] with n hn
    have hRaw := coercive (fun i => c*f i n) (fun i => hc.mul (hf₂ i n)) (fun _ => hcc.mul_right)
    have hI (i : J) : (∑ k, ∫ x, (dirD (b k) (c*f i n) x)^2 ∂μ) =
        (∫ x, (c x*f i n x)*(c x*g i n x) ∂μ) +
          ∑ k, ∫ x, (dirD (b k) c x*f i n x)^2 ∂μ :=
      cutoffEnergy_local_lap_smooth μ b c (f i n) (g i n) hc₁ (hf₂ i n) hcc
        (fun x hx => mollify_distributional_negLap μ b (u i) (a i) _ U x (hu i)
          ((φ n).contDiff_normed (n := (3:ℕ∞))) (φ n).hasCompactSupport_normed (hDist i) (hn x hx))
    simp_rw [hI] at hRaw
    rw [Finset.sum_add_distrib] at hRaw
    exact hRaw)
  have hCancel (i : J) : (∫ x, (c x*u i x)*(c x*a i x) ∂μ) +
      (∑ j, ∫ x, (c x*u i x)*(P i j x*(c x*u j x)) ∂μ) = 0 := by
    have hEq : (fun x => (c x*u i x)*(c x*a i x)) =
        fun x => -(∑ j, (c x*u i x)*(P i j x*(c x*u j x))) := by
      funext x
      by_cases hx : c x=0
      · simp [hx]
      · have hxU := hcu (subset_closure hx)
        rw [hSource i x hxU, mul_neg, mul_neg]; simp only [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
    rw [hEq,integral_neg,integral_finset_sum]
    · ring
    · intro j _
      have h₀ := cutoffLocalValue_memLp μ c (u i) hc.continuous hcc (um i) (iU i)
      have h₁ := cutoffLocalValue_memLp μ (P i j*c) (u j) ((hP i j).continuous.mul hc.continuous)
        hcc.mul_left (um j) (iU j)
      have h₂ := h₀.integrable_mul h₁
      simpa only [Pi.mul_apply,mul_assoc] using h₂
  have hZero : (∑ i, ∫ x, (c x*u i x)*(c x*a i x) ∂μ) +
      (∑ i, ∑ j, ∫ x, (c x*u i x)*(P i j x*(c x*u j x)) ∂μ) = 0 := by
    rw [← Finset.sum_add_distrib]
    simp only [hCancel,Finset.sum_const_zero]
  linarith
#print axioms distributional_vector_cutoff_bound

omit [FiniteDimensional ℝ E] in
/-- Boundary-only estimates along an exhaustion force every component of a
homogeneous square-integrable vector solution to vanish almost everywhere. -/
theorem boundary_cutoff_exhaustion_zero
    (μ : Measure E) (b : I → E) (κ : ℝ) (hκ : 0 < κ)
    (u : J → E → ℝ) (um : ∀ i, Measurable (u i))
    (iU : ∀ i, Integrable (fun x => (u i x)^2) μ)
    (c : ℕ → E → ℝ) (hc : ∀ n, ContDiff ℝ 1 (c n))
    (hOne : ∀ x, ∀ᶠ n in atTop, c n x=1) (hcBound : ∀ n x, |c n x| ≤ 1)
    (d : ℕ → ℝ)
    (hDeriv : ∀ n k x, |dirD (b k) (c n) x| ≤ d n)
    (hdLim : Tendsto d atTop (𝓝 0))
    (hCut : ∀ n, κ * (∑ i, ∫ x, (c n x*u i x)^2 ∂μ) ≤
      ∑ i, ∑ k, ∫ x, (dirD (b k) (c n) x*u i x)^2 ∂μ) :
    ∀ i, u i =ᵐ[μ] 0 := by
  let R := fun n => (Fintype.card I : ℝ)*(d n)^2*(∑ i, ∫ x, (u i x)^2 ∂μ)
  have hL (i : J) : Tendsto (fun n => ∫ x, (c n x*u i x)^2 ∂μ) atTop
      (𝓝 (∫ x, (u i x)^2 ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => (u i x)^2)
    · exact fun n => (((hc n).continuous.measurable.mul (um i)).pow_const 2).aestronglyMeasurable
    · exact iU i
    · intro n
      exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
        have H := pow_le_pow_left₀ (abs_nonneg _) (hcBound n x) 2
        rw [sq_abs,one_pow] at H
        exact mul_le_of_le_one_left (sq_nonneg _) H
    · exact Eventually.of_forall (fun x =>
        (tendsto_const_nhds (x := (u i x)^2)).congr' ((hOne x).mono (fun n hn => by change (u i x)^2 = (c n x * u i x)^2; rw [hn,one_mul])))
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa [R] using ((hdLim.pow 2).const_mul (Fintype.card I : ℝ)).mul_const
      (∑ i, ∫ x, (u i x)^2 ∂μ)
  have hEd (n : ℕ) (i : J) (k : I) :
      (∫ x, (dirD (b k) (c n) x*u i x)^2 ∂μ) ≤ (d n)^2*(∫ x, (u i x)^2 ∂μ) := by
    have H (x : E) : (dirD (b k) (c n) x*u i x)^2 ≤ (d n)^2*(u i x)^2 := by
      have J := pow_le_pow_left₀ (abs_nonneg _) (hDeriv n k x) 2
      rw [sq_abs] at J
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right J (sq_nonneg _)
    have hF : Integrable (fun x => (dirD (b k) (c n) x*u i x)^2) μ := by
      exact ((iU i).const_mul _).mono'
        ((((dirD_contDiff (b k) _ (hc n) (m := 0) (by norm_num)).continuous.measurable.mul
          (um i)).pow_const 2).aestronglyMeasurable)
        (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))] using H x))
    rw [← integral_const_mul]
    exact integral_mono hF ((iU i).const_mul _) H
  have hB (n : ℕ) : κ*(∑ i, ∫ x, (c n x*u i x)^2 ∂μ) ≤ R n := by
    refine (hCut n).trans ?_
    calc
      _ ≤ ∑ i, ∑ _ : I, (d n)^2 * ∫ x, (u i x)^2 ∂μ :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hEd n i k))
      _ = R n := by simp [R,Finset.mul_sum,mul_assoc]
  have hFin := le_of_tendsto_of_tendsto
    ((tendsto_finset_sum Finset.univ fun i _ => hL i).const_mul κ) hR
    (Eventually.of_forall hB)
  have hs : (∑ i, ∫ x, (u i x)^2 ∂μ) ≤ 0 := nonpos_of_mul_nonpos_right hFin hκ
  intro i
  have hᵢ : ∫ x, (u i x)^2 ∂μ = 0 := by
    apply le_antisymm _ (integral_nonneg (fun _ => sq_nonneg _))
    exact (Finset.single_le_sum (fun j _ => integral_nonneg (fun _ => sq_nonneg (u j _)))
      (Finset.mem_univ i)).trans hs
  have hAE := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun x => sq_nonneg (u i x))) (iU i)).1 hᵢ
  filter_upwards [hAE] with x hx
  exact (pow_eq_zero hx : u i x = 0)

#print axioms boundary_cutoff_exhaustion_zero
end SignedTFIM
