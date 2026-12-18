import TaggedStationaryCompensator
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace TaggedAlphaTwo
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : ℝ}

theorem actual_stationary_compensator_uniform_in_probability
    (η : StationarySignOccupations μ ρ) (h0 : 0≤ρ) (h1 : ρ≤1)
    (θ cPlus cMinus H : ℝ) (hH : 0≤H) {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ) :
    ∀ᶠ T : ℝ in atTop, ∃ bad : Set Ω, MeasurableSet bad ∧ μ.real bad < δ ∧
      ∀ ω ∉ bad, ∀ t∈Icc 0 H,
        ‖actualJumpCompensator η θ T cPlus cMinus t ω -
          (t:ℂ)*((-θ^2*(1-ρ)*(cPlus+cMinus)/4:ℝ):ℂ)‖ < ε := by
  let K := fixedVariance ρ θ cPlus cMinus
  let A := brownianScale
  let limitCoeff : ℂ := ((-θ^2*(1-ρ)*(cPlus+cMinus)/4:ℝ):ℂ)
  let E := stationaryMarkedExponent ρ cPlus cMinus θ
  have hv : Tendsto (fun T : ℝ => H^2*K*(T/(A T)^2)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] using
      (brownian_scale_ratio_zero.pow 2).const_mul (H^2*K)
  have hd : Tendsto (fun T : ℝ => H*‖E T-limitCoeff‖) atTop (𝓝 0) := by
    have ha : Tendsto E atTop (𝓝 limitCoeff) := asymmetric_boundary_marked_exponent ρ cPlus cMinus θ
    simpa only [sub_self,norm_zero,mul_zero] using (ha.sub_const limitCoeff).norm.const_mul H
  have hTh : ∀ᶠ T : ℝ in atTop, H^2*K*(T/(A T)^2)^2 < (ε/2)^2*δ :=
    hv.eventually (gt_mem_nhds (by positivity))
  have hErr : ∀ᶠ T : ℝ in atTop, H*‖E T-limitCoeff‖ < ε/2 :=
    hd.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hTh,hErr,log_time_eventually_pos] with T hvT hdT hT
  have hA : 0<A T := Real.sqrt_pos.mpr (mul_pos hT.1 (by linarith [hT.2]))
  obtain ⟨Y,hYm,hYi,hY0,hYmean,hY⟩ := actual_stationary_compensator_square_rate
    η h0 h1 θ T cPlus cMinus H hA hT.1.le hH
  let bad : Set Ω := {ω | (ε/2)^2 ≤ Y ω}
  have hbad : MeasurableSet bad := measurableSet_le measurable_const hYm
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ:=μ)
    (Eventually.of_forall hY0) hYi ((ε/2)^2)
  have hbδ : μ.real bad < δ :=
    lt_of_mul_lt_mul_left (hMarkov.trans_lt (hYmean.trans_lt hvT)) (sq_nonneg _)
  refine ⟨bad,hbad,hbδ,?_⟩
  intro ω hω t ht
  have hbY : Y ω < (ε/2)^2 := lt_of_not_ge hω
  have hsquare := (hY ω t ht.1 ht.2).trans_lt hbY
  have hrandom : ‖actualJumpCompensator η θ T cPlus cMinus t ω-(t:ℂ)*E T‖<ε/2 :=
    (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsquare
  have hdet : ‖(t:ℂ)*(E T-limitCoeff)‖<ε/2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt hdT
  change ‖actualJumpCompensator η θ T cPlus cMinus t ω-(t:ℂ)*limitCoeff‖<ε
  rw [show actualJumpCompensator η θ T cPlus cMinus t ω-(t:ℂ)*limitCoeff =
    (actualJumpCompensator η θ T cPlus cMinus t ω-(t:ℂ)*E T)+(t:ℂ)*(E T-limitCoeff) by ring]
  exact (norm_add_le _ _).trans_lt (by linarith)

end TaggedAlphaTwo
