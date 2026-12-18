import TaggedStableLimit
open Set Finset MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace TaggedStable
open TaggedAlphaTwo
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : ℝ}

noncomputable def stableVarianceConstant (ρ α θ : ℝ) :=
  ρ*(1-ρ)*varianceEnvelope θ^2*
    (∑' n : ℕ,((n:ℝ)+1)^(2*(fluctuationExponent α-1-α)))

theorem actual_stable_uniform_square (η : StationarySignOccupations μ ρ)
    (h0 : 0≤ρ) (h1 : ρ≤1) {α θ cPlus cMinus T H : ℝ}
    (hα1 : 3/2≤α) (hα2 : α<2) (hT : 0<T) (hH : 0≤H) :
    let C := 2*cPlus^2*stableVarianceConstant ρ α θ+2*cMinus^2*stableVarianceConstant ρ α (-θ)
    ∃ Y : Ω→ℝ, Measurable Y ∧ Integrable Y μ ∧ (∀ ω,0≤Y ω) ∧
      (∫ ω,Y ω ∂μ)≤C*(T*H/(stableScale α T)^(fluctuationExponent α))^2 ∧
      ∀ ω t, 0≤t → t≤H → ‖actualStableCompensator η α θ cPlus cMinus T t ω -
        (t:ℂ)*stableMeanExponent ρ α θ cPlus cMinus T‖^2≤Y ω := by
  dsimp only
  let A := stableScale α T
  let B := T*H
  have hA : 0<A := Real.rpow_pos_of_pos hT _
  have hB : 0≤B := mul_nonneg hT.le hH
  have hα : 1<α := by linarith
  obtain ⟨Yp,hmp,hip,hp,hEp,hP⟩ := stable_side_time_bound η h0 h1 true hα1 hα2 hA hB θ
  obtain ⟨Ym,hmm,him,hm,hEm,hM⟩ := stable_side_time_bound η h0 h1 false hα1 hα2 hA hB (-θ)
  let cp := 2*cPlus^2
  let cm := 2*cMinus^2
  let Y ω := cp*Yp ω+cm*Ym ω
  have hcp : 0≤cp := by dsimp [cp]; positivity
  have hcm : 0≤cm := by dsimp [cm]; positivity
  refine ⟨Y,(hmp.const_mul _).add (hmm.const_mul _),(hip.const_mul _).add (him.const_mul _),
    (fun ω => add_nonneg (mul_nonneg hcp (hp ω)) (mul_nonneg hcm (hm ω))),?_ ,?_⟩
  · dsimp only [Y]
    rw [integral_add (hip.const_mul cp) (him.const_mul cm),integral_const_mul,integral_const_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hEp hcp) (mul_le_mul_of_nonneg_left hEm hcm)).trans_eq
      (by dsimp only [A,B,cp,cm,stableVarianceConstant]; ring)
  · intro ω t ht htH
    rw [actual_stable_compensator_decompose η h0 h1 hα hT ht ω]
    let Xp := ∫ s in Icc 0 (T*t),signedWeighted η (powerJump α θ A) ρ true (s,ω)
    let Xm := ∫ s in Icc 0 (T*t),signedWeighted η (powerJump α (-θ) A) ρ false (s,ω)
    change ‖(cPlus:ℂ)*Xp+(cMinus:ℂ)*Xm‖^2≤Y ω
    have hp' : ‖Xp‖^2≤Yp ω := hP ω (T*t) (mul_nonneg hT.le ht)
      (mul_le_mul_of_nonneg_left htH hT.le)
    have hm' : ‖Xm‖^2≤Ym ω := hM ω (T*t) (mul_nonneg hT.le ht)
      (mul_le_mul_of_nonneg_left htH hT.le)
    have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ((cPlus:ℂ)*Xp) ((cMinus:ℂ)*Xm)) 2
    have hsq : (|cPlus| * ‖Xp‖+|cMinus| * ‖Xm‖)^2≤cp*‖Xp‖^2+cm*‖Xm‖^2 := by
      dsimp only [cp,cm]
      rw [←sq_abs cPlus,←sq_abs cMinus]
      nlinarith only [sq_nonneg (|cPlus| * ‖Xp‖-|cMinus| * ‖Xm‖)]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at hs
    exact (hs.trans hsq).trans (add_le_add (mul_le_mul_of_nonneg_left hp' hcp) (mul_le_mul_of_nonneg_left hm' hcm))

theorem actual_stable_compensator_uniform_in_probability
    (η : StationarySignOccupations μ ρ) (h0 : 0≤ρ) (h1 : ρ≤1)
    {α θ cPlus cMinus H : ℝ} (hα1 : 3/2≤α) (hα2 : α<2) (hH : 0≤H)
    {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ) :
    ∀ᶠ T : ℝ in atTop, ∃ bad : Set Ω, MeasurableSet bad ∧ μ.real bad < δ ∧
      ∀ ω ∉ bad, ∀ t∈Icc 0 H,
        ‖actualStableCompensator η α θ cPlus cMinus T t ω -
          (t:ℂ)*stableLimitExponent ρ α θ cPlus cMinus‖ < ε := by
  let K := 2*cPlus^2*stableVarianceConstant ρ α θ+2*cMinus^2*stableVarianceConstant ρ α (-θ)
  let E := stableMeanExponent ρ α θ cPlus cMinus
  let lim := stableLimitExponent ρ α θ cPlus cMinus
  have hα : 1<α := by linarith
  have hv : Tendsto (fun T : ℝ => K*(T*H/(stableScale α T)^(fluctuationExponent α))^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] using
      ((stable_ratio_zero (H:=H) hα1 hα2).pow 2).const_mul K
  have hd : Tendsto (fun T : ℝ => H*‖E T-lim‖) atTop (𝓝 0) := by
    have he : Tendsto E atTop (𝓝 lim) := stable_mean_limit hα hα2
    simpa only [sub_self,norm_zero,mul_zero] using (he.sub_const lim).norm.const_mul H
  have hTh : ∀ᶠ T : ℝ in atTop, K*(T*H/(stableScale α T)^(fluctuationExponent α))^2 < (ε/2)^2*δ :=
    hv.eventually (gt_mem_nhds (by positivity))
  have hErr : ∀ᶠ T : ℝ in atTop, H*‖E T-lim‖ < ε/2 :=
    hd.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hTh,hErr,eventually_gt_atTop (0:ℝ)] with T hvT hdT hT
  obtain ⟨Y,hYm,hYi,hY0,hYmean,hY⟩ := actual_stable_uniform_square η h0 h1
    (θ:=θ) (cPlus:=cPlus) (cMinus:=cMinus) hα1 hα2 hT hH
  let bad : Set Ω := {ω | (ε/2)^2≤Y ω}
  have hbad : MeasurableSet bad := measurableSet_le measurable_const hYm
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ:=μ)
    (Eventually.of_forall hY0) hYi ((ε/2)^2)
  have hbδ : μ.real bad < δ :=
    lt_of_mul_lt_mul_left (hMarkov.trans_lt (hYmean.trans_lt hvT)) (sq_nonneg _)
  refine ⟨bad,hbad,hbδ,?_⟩
  intro ω hω t ht
  have hbY : Y ω < (ε/2)^2 := lt_of_not_ge hω
  have hRandom : ‖actualStableCompensator η α θ cPlus cMinus T t ω-(t:ℂ)*E T‖<ε/2 :=
    (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ((hY ω t ht.1 ht.2).trans_lt hbY)
  have hDet : ‖(t:ℂ)*(E T-lim)‖<ε/2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt hdT
  change ‖actualStableCompensator η α θ cPlus cMinus T t ω-(t:ℂ)*lim‖<ε
  rw [show actualStableCompensator η α θ cPlus cMinus T t ω-(t:ℂ)*lim =
    (actualStableCompensator η α θ cPlus cMinus T t ω-(t:ℂ)*E T)+(t:ℂ)*(E T-lim) by ring]
  exact (norm_add_le _ _).trans_lt (by linarith)
end TaggedStable
