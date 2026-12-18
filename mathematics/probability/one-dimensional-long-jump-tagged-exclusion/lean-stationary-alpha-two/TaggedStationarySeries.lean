import TaggedStationaryVariance
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace TaggedAlphaTwo
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem summable_jump_norm (θ A : ℝ) (hA : 0<A) : Summable (fun n => ‖oneSidedJumpTerm θ A n‖) := by
  obtain ⟨N,hN⟩ := exists_nat_ge A
  exact (summable_nat_add_iff N).mp (tail_jump_series θ A hA N (by linarith))

theorem square_jump_summable_bound (θ A : ℝ) (hA : 0<A) :
    Summable (fun n => ‖oneSidedJumpTerm θ A n‖^2) ∧
    (∑' n, ‖oneSidedJumpTerm θ A n‖^2) ≤
      (varianceEnvelope θ / A^2)^2 * ∑' n : ℕ, 1/((n:ℝ)+1)^2 := by
  have hh : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  have hd n : ‖oneSidedJumpTerm θ A n‖^2 ≤
      (varianceEnvelope θ / A^2)^2 * (1/((n:ℝ)+1)^2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (power_jump_l2_envelope θ A hA n) 2
    simpa only [div_pow,div_eq_mul_inv,one_mul,mul_pow,inv_pow] using h
  have hh' := hh.mul_left ((varianceEnvelope θ / A^2)^2)
  have hs := Summable.of_nonneg_of_le (fun n => sq_nonneg ‖oneSidedJumpTerm θ A n‖) hd hh'
  exact ⟨hs,by rw [←tsum_mul_left]; exact hs.tsum_le_tsum hd hh'⟩

noncomputable def stationaryCenteredSeries (a : ℕ→ℂ) (η : ℕ→Ω→ℝ) (ρ : ℝ) (ω : Ω) : ℂ :=
  ∑' n,a n*((ρ-η n ω : ℝ):ℂ)

theorem stationary_centered_series_variance (a : ℕ→ℂ) (η : ℕ→Ω→ℝ) (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ≤1)
    (ha : Summable (fun n => ‖a n‖)) (ha2 : Summable (fun n => ‖a n‖^2))
    (hM : ∀ i,Measurable (η i)) (hB : ∀ i,∀ᵐ ω ∂μ,η i ω=0 ∨ η i ω=1)
    (hInd : Pairwise (fun i j => IndepFun (η i) (η j) μ))
    (hMean : ∀ i,(∫ ω,η i ω ∂μ)=ρ) :
    (∫ ω,‖stationaryCenteredSeries a η ρ ω‖^2 ∂μ) = ρ*(1-ρ)*∑' n,‖a n‖^2 := by
  let f n ω := a n*((ρ-η n ω : ℝ):ℂ)
  let L := ∑' n,‖a n‖
  have hL : 0≤L := tsum_nonneg (fun _ => norm_nonneg _)
  have hω : ∀ᵐ ω ∂μ, ∀ n,‖f n ω‖≤‖a n‖ := by
    filter_upwards [ae_all_iff.mpr hB] with ω hω n
    dsimp [f]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rcases hω n with h|h <;> rw [h] <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hm (N : ℕ) : Measurable (fun ω => ‖∑ n∈Finset.range N,f n ω‖^2) := by
    apply Measurable.pow_const
    apply Measurable.norm
    apply Finset.measurable_sum
    intro i hi
    exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_const.sub (hM i)))
  have hd : Tendsto (fun N : ℕ => ∫ ω,‖∑ n∈Finset.range N,f n ω‖^2 ∂μ)
      atTop (𝓝 (∫ ω,‖stationaryCenteredSeries a η ρ ω‖^2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => L^2)
      (Filter.Eventually.of_forall (fun N => (hm N).aestronglyMeasurable)) ?_
      (integrable_const _) ?_
    · exact Filter.Eventually.of_forall (fun N => by
        filter_upwards [hω] with ω hh
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n _ => hh n)).trans
          (ha.sum_le_tsum _ (fun n _ => norm_nonneg _))))
    · filter_upwards [hω] with ω hh
      have hs := (Summable.of_nonneg_of_le (fun n => norm_nonneg (f n ω)) hh ha).of_norm
      exact (hs.hasSum.tendsto_sum_nat.norm.pow 2)
  have he (N : ℕ) := finite_complex_occupation_variance (Finset.range N) a η ρ hρ0 hρ1 hM hB hInd hMean
  change ∀ N : ℕ,(∫ ω,‖∑ i∈Finset.range N,f i ω‖^2 ∂μ) = _ at he
  rw [show (fun N : ℕ => ∫ ω,‖∑ n∈Finset.range N,f n ω‖^2 ∂μ) =
      (fun N : ℕ => ρ*(1-ρ)*∑ n∈Finset.range N,‖a n‖^2) from funext he] at hd
  exact tendsto_nhds_unique hd (ha2.hasSum.tendsto_sum_nat.const_mul _)

theorem stationary_centered_series_mean (a : ℕ→ℂ) (η : ℕ→Ω→ℝ) (ρ : ℝ)
    (hρ0 : 0≤ρ) (hρ1 : ρ≤1) (ha : Summable (fun n => ‖a n‖))
    (hM : ∀ i,Measurable (η i)) (hB : ∀ i,∀ᵐ ω ∂μ,η i ω=0 ∨ η i ω=1)
    (hMean : ∀ i,(∫ ω,η i ω ∂μ)=ρ) :
    (∫ ω,stationaryCenteredSeries a η ρ ω ∂μ)=0 := by
  let f n ω := a n*((ρ-η n ω : ℝ):ℂ)
  let L := ∑' n,‖a n‖
  have hω : ∀ᵐ ω ∂μ, ∀ n,‖f n ω‖≤‖a n‖ := by
    filter_upwards [ae_all_iff.mpr hB] with ω hω n
    dsimp [f]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rcases hω n with h|h <;> rw [h] <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hm n : Measurable (f n) := measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp (measurable_const.sub (hM n)))
  have hfi n : Integrable (f n) μ :=
    Integrable.of_bound (hm n).aestronglyMeasurable ‖a n‖ (hω.mono (fun _ hw => hw n))
  have hd : Tendsto (fun N : ℕ => ∫ ω,∑ n∈Finset.range N,f n ω ∂μ)
      atTop (𝓝 (∫ ω,stationaryCenteredSeries a η ρ ω ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => L)
      (Filter.Eventually.of_forall (fun N =>
        (Finset.measurable_sum (Finset.range N) (fun n _ => hm n)).aestronglyMeasurable)) ?_
      (integrable_const _) ?_
    · exact Filter.Eventually.of_forall (fun N => by
        filter_upwards [hω] with ω hω
        exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n _ => hω n)).trans
          (ha.sum_le_tsum _ (fun n _ => norm_nonneg _))))
    · filter_upwards [hω] with ω hh
      exact (Summable.of_nonneg_of_le (fun n => norm_nonneg (f n ω)) hh ha).of_norm.hasSum.tendsto_sum_nat
  have hfz (n : ℕ) : (∫ ω,f n ω ∂μ)=0 := by
    have hb := stationary_occupation_bernoulli hρ0 hρ1 (hM n) (hB n) (hMean n)
    dsimp [f]
    rw [integral_const_mul,integral_complex_ofReal,hb.2.1]
    simp
  have hfSum (N : ℕ) : (∫ ω,∑ n∈Finset.range N,f n ω ∂μ)=0 := by
    rw [integral_finset_sum _ (fun n _ => hfi n)]
    simp [hfz]
  exact tendsto_nhds_unique hd (by simpa only [hfSum] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0)))
end TaggedAlphaTwo
