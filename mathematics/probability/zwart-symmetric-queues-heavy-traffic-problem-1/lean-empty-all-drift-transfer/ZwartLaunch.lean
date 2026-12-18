import ZwartReset
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace ZwartEmpty
variable {Ω : Type*} [MeasurableSpace Ω]

theorem positive_stationary_launch (stat : ℕ→Measure Ω)
    (W : ℕ→Ω→ℝ) (Y : ℕ→Ω→ℝ→ℝ) (time : ℕ→ℝ) (τ : ℕ→Ω→ℝ)
    {C : ℝ} {u v : ℝ≥0∞} (hu : 0<u) (hv : 0<v) (huT : u<⊤) (hvT : v<⊤)
    (hstart : Tendsto (fun r=>stat r ((W r)⁻¹' Iic C)) atTop (𝓝 u))
    (hend : Tendsto (fun r=>stat r ((fun ω=>Y r ω (time r)-W r ω)⁻¹' Iio (-C))) atTop (𝓝 v))
    (hIndep : ∀ r,IndepFun (W r) (fun ω=>Y r ω (time r)-W r ω) (stat r))
    (hTime : ∀ᶠ r in atTop,0<time r)
    (h0 : ∀ r ω,0≤Y r ω 0)
    (hRight : ∀ (r : ℕ) (ω : Ω) (t : ℝ), t∈Icc 0 (time r)→ContinuousWithinAt (Y r ω) (Ici t) t)
    (hNoNegativeJump : ∀ (r : ℕ) (ω : Ω) (t : ℝ), t∈Ioc 0 (time r)→∃ u≤Y r ω t,Tendsto (Y r ω) (𝓝[<] t) (𝓝 u))
    (hFirstHit : ∀ (r : ℕ) (ω : Ω) (t : ℝ), t∈Icc 0 (time r)→ reflectedWork (Y r ω) t=0 → τ r ω∈Icc 0 (time r)) :
    ∃ p : ℝ≥0∞,0<p ∧ p<⊤ ∧ ∀ᶠ r in atTop,p≤stat r {ω | τ r ω∈Icc 0 (time r)} := by
  have hu2 : (0:ℝ≥0∞)<u/2 := ENNReal.div_pos hu.ne' (by norm_num)
  have hv2 : (0:ℝ≥0∞)<v/2 := ENNReal.div_pos hv.ne' (by norm_num)
  have hu' : u/2<u := (ENNReal.div_lt_iff (by norm_num) (by norm_num)).2
    (by simpa [mul_comm] using ENNReal.mul_lt_mul_right' hu.ne' huT.ne (by norm_num : (1:ℝ≥0∞)<2))
  have hv' : v/2<v := (ENNReal.div_lt_iff (by norm_num) (by norm_num)).2
    (by simpa [mul_comm] using ENNReal.mul_lt_mul_right' hv.ne' hvT.ne (by norm_num : (1:ℝ≥0∞)<2))
  refine ⟨u/2*(v/2),ENNReal.mul_pos hu2.ne' hv2.ne',ENNReal.mul_lt_top
    (hu'.trans huT) (hv'.trans hvT),?_⟩
  filter_upwards [hstart.eventually_const_lt hu',hend.eventually_const_lt hv',hTime] with r hStart hEnd hT
  refine (mul_le_mul' hStart.le hEnd.le).trans ?_
  rw [← (hIndep r).measure_inter_preimage_eq_mul (Iic C) (Iio (-C)) measurableSet_Iic measurableSet_Iio]
  apply measure_mono
  intro ω h
  have hs : W r ω≤C := h.1
  have ht : Y r ω (time r)-W r ω< -C := h.2
  obtain ⟨t,ht,hW⟩ := reflected_work_at_first_downcrossing hT (h0 r ω)
    (by linarith) (hRight r ω) (hNoNegativeJump r ω)
  exact hFirstHit r ω t ht hW

end ZwartEmpty
