import TFIMGibbsMassLimit
namespace SignedTFIM
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I] [DecidableEq I] [HasContDiffBump E]

theorem L2_vec_pairing_components (ν : Measure E)
    (q g : Lp (EuclideanSpace ℝ I) 2 ν) :
    ⟪q,g⟫_ℝ = ∑ i, ∫ x, (q x) i*(g x) i ∂ν := by
  rw [L2.inner_def]
  have hS := integral_finset_sum (μ := ν) Finset.univ (fun i _ =>
    show Integrable (fun x => (q x) i*(g x) i) ν from
      (euclidLp_component_mem ν q i).integrable_mul (euclidLp_component_mem ν g i))
  rw [← hS]
  apply integral_congr_ae
  filter_upwards with x
  simp only [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]
  rfl

theorem gibbsVector_testGrad_inner (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (b : I → E) (q : Lp (EuclideanSpace ℝ I) 2 ν) (τ : compactC1 (E := E)) :
    ⟪q,testGradLp (μ := ν) b τ⟫_ℝ =
      ∑ i, ∫ x, (q x) i*dirD (b i) τ.val x ∂ν := by
  rw [L2_vec_pairing_components]
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [(testGrad_memLp (μ := ν) b τ).coeFn_toLp] with x hx
  change (testGradLp (μ := ν) b τ) x = testGradRaw b τ x at hx
  rw [hx]
  rfl

/-- Uniformly bounded C¹ observables with bounded directional derivatives
are legitimate tests in the scalar closed weak equation. -/
theorem scalarClosedWeak_test_bounded
    (ν : Measure E) [IsFiniteMeasure ν] (b : I → E)
    (r f : Lp ℝ 2 ν) (q : Lp (EuclideanSpace ℝ I) 2 ν) (s : ℝ)
    (H : ∀ τ : compactC1 (E := E),
      s*⟪r,testValueLp (μ := ν) τ⟫_ℝ + ⟪q,testGradLp (μ := ν) b τ⟫_ℝ =
        ⟪f,testValueLp (μ := ν) τ⟫_ℝ)
    (g : E → ℝ) (hg : ContDiff ℝ 1 g)
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ x, |g x| ≤ C)
    (hGrad : ∀ i x, |dirD (b i) g x| ≤ C) :
    s*(∫ x, r x*g x ∂ν) + (∑ i, ∫ x, (q x) i*dirD (b i) g x ∂ν) =
      ∫ x, f x*g x ∂ν := by
  obtain ⟨D,hD,hDer⟩ := largeCutoff_dirD_bound (E := E) b
  let χ := largeCutoff E
  let τ (n : ℕ) : compactC1 (E := E) := ⟨χ n*g,
    ((largeCutoff_smooth n).of_le (by norm_num)).mul hg, (largeCutoff_compact n).mul_right⟩
  let r₁ (n : ℕ) := ∫ x, r x*(τ n).val x ∂ν
  let f₁ (n : ℕ) := ∫ x, f x*(τ n).val x ∂ν
  let q₁ (n : ℕ) (i : I) := ∫ x, (q x) i*dirD (b i) (τ n).val x ∂ν
  have hv (a : Lp ℝ 2 ν) : Tendsto (fun n => ∫ x, a x*(τ n).val x ∂ν) atTop
      (𝓝 (∫ x, a x*g x ∂ν)) := by
    have ai : Integrable (fun x => a x) ν := (Lp.memLp a).integrable (by norm_num)
    apply tendsto_integral_of_dominated_convergence (fun x => |a x| *C)
    · intro n
      exact (Lp.aestronglyMeasurable a).mul ((τ n).property.1.continuous.aestronglyMeasurable)
    · exact ai.abs.mul_const C
    · intro n
      filter_upwards with x
      change ‖a x*((χ n x)*g x)‖ ≤ _
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul (largeCutoff_upper n x) (hBound x) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul C)) (abs_nonneg _)
    · filter_upwards with x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [largeCutoff_eventually_one x] with n hn
      change a x*g x = a x*(largeCutoff E n x*g x)
      rw [hn,one_mul]
  have hQ (i : I) : Tendsto (fun n => q₁ n i) atTop
      (𝓝 (∫ x, (q x) i*dirD (b i) g x ∂ν)) := by
    have qi := euclidLp_component_mem ν q i
    have qI := qi.integrable (by norm_num : (1:ENNReal) ≤ 2)
    have hDiff n : ContDiff ℝ 1 (χ n) := (largeCutoff_smooth n).of_le (by norm_num)
    have hEq (n : ℕ) (x : E) : dirD (b i) (τ n).val x =
        dirD (b i) (χ n) x*g x+χ n x*dirD (b i) g x :=
      dirD_mul_of_diff _ _ _ _ ((hDiff n).differentiable le_rfl x) (hg.differentiable le_rfl x)
    have hOut (n : ℕ) (x : E) : |dirD (b i) (χ n) x| ≤ D := by
      refine (hDer n i x).trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hD (show (0:ℝ) ≤ n by positivity)]
    apply tendsto_integral_of_dominated_convergence (fun x => |(q x) i| *(D*C+C))
    · intro n
      exact qi.aestronglyMeasurable.mul
        ((dirD_contDiff (b i) _ (τ n).property.1 (m := 0) (by norm_num)).continuous.aestronglyMeasurable)
    · exact qI.abs.mul_const _
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_mul,hEq]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      simpa only [one_mul] using add_le_add (mul_le_mul (hOut n x) (hBound x) (abs_nonneg _) hD)
        (mul_le_mul (largeCutoff_upper n x) (hGrad i x) (abs_nonneg _) zero_le_one)
    · filter_upwards with x
      have hInv : Tendsto (fun n : ℕ => D*((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
        have H := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ)
          (tendsto_natCast_atTop_atTop (R := ℝ)))
        simpa using tendsto_const_nhds.mul H
      have hD0 : Tendsto (fun n => dirD (b i) (χ n) x) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n => ?_) hInv
        simpa only [Real.norm_eq_abs, div_eq_mul_inv] using hDer n i x
      have hC1 : Tendsto (fun n => χ n x) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' ((largeCutoff_eventually_one x).mono (fun n h => h.symm))
      have hSum := (hD0.mul (tendsto_const_nhds (x := g x))).add
        (hC1.mul (tendsto_const_nhds (x := dirD (b i) g x)))
      simpa only [hEq,zero_mul,one_mul,zero_add] using tendsto_const_nhds.mul hSum
  have hT := ((tendsto_const_nhds (x := s)).mul (hv r)).add (tendsto_finset_sum Finset.univ (fun i _ => hQ i))
  have hSame (n : ℕ) : s*r₁ n + ∑ i, q₁ n i = f₁ n := by
    have h := H (τ n)
    change s*⟪r,compactContinuousLp (μ := ν) (embedCompactTest (τ n))⟫_ℝ + _ =
        ⟪f,compactContinuousLp (μ := ν) (embedCompactTest (τ n))⟫_ℝ at h
    rw [scalarLp_compactContinuous_inner_integral ν r _,scalarLp_compactContinuous_inner_integral ν f _,
      gibbsVector_testGrad_inner] at h
    exact h
  exact tendsto_nhds_unique hT ((hv f).congr' (Eventually.of_forall (fun n => (hSame n).symm)))

#print axioms scalarClosedWeak_test_bounded
end SignedTFIM
