import ZwartPhysicalTail
import ZwartQueueTight
open Finset Set MeasureTheory Filter Topology
open scoped BigOperators ENNReal
namespace ZwartStationary
variable {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]

theorem tendsto_probability_zero {s : ℕ → ℝ≥0∞}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, s n ≤ ENNReal.ofReal η) :
    Tendsto s atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  by_cases hh : ε = ⊤
  · simp [hh]
  · have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hh
    simpa [ENNReal.ofReal_toReal hh] using h ε.toReal he

theorem choose_dyadic_tail_level {δ C ε η : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ L : ℕ, 2*(1/2:ℝ)^L ≤ ε ∧
      (1+C)*(24/(Real.log (3/2)*δ)^4)*(64/81)^L*(1-(64/81:ℝ))⁻¹ ≤ η := by
  let D := (1+C)*(24/(Real.log (3/2)*δ)^4)*(1-(64/81:ℝ))⁻¹
  have hlog : 0 < Real.log (3/2) := lt_of_lt_of_le (by norm_num) log_threeHalves_lower
  have hD : 0 < D := by dsimp [D]; positivity
  have h₁ : Tendsto (fun L : ℕ => 2*(1/2:ℝ)^L) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).const_mul (2:ℝ)
  have h₂ : Tendsto (fun L : ℕ => D*(64/81:ℝ)^L) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 64/81)
      (by norm_num : (64/81:ℝ) < 1)).const_mul D
  obtain ⟨L, hL, hL'⟩ := (((tendsto_order.1 h₁).2 _ hε).and ((tendsto_order.1 h₂).2 _ hη)).exists
  refine ⟨L, hL.le, ?_⟩
  convert hL'.le using 1 <;> dsimp [D] <;> ring

theorem actual_stationary_big_residual_limit
    (μ : ℕ → Measure Ω) (X : ℕ → Ω → Trace I) (T r b : ℕ → ℝ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (J : ℕ → ℕ)
    {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ᶠ n in atTop, 0 < r n)
    (hInt : Tendsto (fun n => ∫ u in Ioi (ZwartDyadic.K (r n) (J n)), u ∂ν) atTop (𝓝 0))
    (hlocal : ∀ κ > 0, ∃ M : ℕ → ℕ, ∃ c > 0,
      (∀ᶠ n in atTop, (M n : ℝ) ≤ c * r n) ∧
      ∀ δ > 0, ∀ L, ∀ᶠ n in atTop,
      μ n {x | ∃ t ∈ Set.Icc 0 (T n),
        (8*(M n:ℝ)*(∫ u in Ioi (ZwartDyadic.K (r n) (J n)), u ∂ν) +
          r n*(4*δ+2*(1/2)^L)) < (X n x).bigMass (b n) t} ≤
        ENNReal.ofReal (κ + (1+C)*(24/(Real.log (3/2)*δ)^4)*
          (64/81)^L*(1-(64/81:ℝ))⁻¹)) :
    ∀ ε > 0, Tendsto (fun n => μ n {x | ∃ t ∈ Set.Icc 0 (T n),
      ε*(r n) < (X n x).bigMass (b n) t}) atTop (𝓝 0) := by
  intro ε hε
  apply tendsto_probability_zero
  intro η hη
  let δ := ε/16
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨L,hL,hL'⟩ := choose_dyadic_tail_level hδ hC (show 0 < ε/4 by positivity)
    (show 0 < η/2 by positivity)
  obtain ⟨M,c,hc,hM,hE⟩ := hlocal (η/2) (by positivity)
  have hcut : ∀ᶠ n in atTop, (∫ u in Ioi (ZwartDyadic.K (r n) (J n)), u ∂ν) < ε/(16*c) :=
    (tendsto_order.1 hInt).2 _ (by positivity)
  filter_upwards [hr,hM,hE δ hδ L,hcut] with n hn hM' hE' hI
  have hnM : 8*(M n:ℝ)*(∫ u in Ioi (ZwartDyadic.K (r n) (J n)), u ∂ν) ≤ ε/2*r n := by
    have h0 : 0 ≤ (M n:ℝ) := by positivity
    have hK := mul_le_mul_of_nonneg_left hI.le h0
    have hK' := mul_le_mul_of_nonneg_right hM' (show 0 ≤ ε/(16*c) by positivity)
    have hq : c*r n*(ε/(16*c)) = ε/16*r n := by field_simp <;> ring
    rw [hq] at hK'
    linarith
  have hδL : 4*δ+2*(1/2:ℝ)^L ≤ ε/2 := by dsimp [δ]; linarith
  refine (measure_mono ?_).trans (hE'.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro x ⟨t,ht,h⟩
    exact ⟨t,ht,lt_of_le_of_lt (by nlinarith only
      [hnM, mul_le_mul_of_nonneg_left hδL hn.le]) h⟩
  · linarith

end ZwartStationary
