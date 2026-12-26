import KleinGordonActualRealSourceForcing

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

theorem real_resonance_denominator_lower (t : ℝ) (ht : 1≤t) (hu : t<firstOddResonance)
    (n : ℤ) (hn : n%2=1) :
    (firstOddResonance-t)/3≤‖(t:ℂ)^2-((n:ℂ)^2-1)‖ := by
  have hμ := firstOddResonance_range
  have hμ2 := firstOddResonance_sq
  rw [show (t:ℂ)^2-((n:ℂ)^2-1)=((t^2-((n:ℝ)^2-1):ℝ):ℂ) by push_cast;rfl,
    Complex.norm_real,Real.norm_eq_abs]
  rcases odd_lambda_gap n hn with h|h
  · rw [h,sub_zero,abs_of_nonneg (sq_nonneg t)]
    nlinarith [mul_nonneg (show 0≤t-1 by linarith) (show 0≤t+1 by linarith)]
  · have h8 : t^2<8 := by nlinarith [mul_pos (sub_pos.mpr hu) (show 0<firstOddResonance+t by linarith)]
    rw [abs_of_neg (by linarith : t^2-((n:ℝ)^2-1)<0)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.le) (show 0≤firstOddResonance+t-1 by linarith)]

/-- The true physical Wiener coefficient field is bounded by the precise
first-resonance inverse loss applied to its actual complete nonlinear source. -/
theorem actual_real_resonance_inverse_bound (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (t : ℝ) (ht : 1≤t) (hu : t<firstOddResonance) :
    let f := actualRealBorelRay c C q hc3 hC hq hc
    ‖f t‖≤3/(firstOddResonance-t)*‖rayNonlinear (shiftedOddCoefficient c) f t‖ := by
  let f := actualRealBorelRay c C q hc3 hC hq hc
  let G := rayNonlinear (shiftedOddCoefficient c) f
  obtain ⟨ho,he⟩ := actualRealBorelRay_mode_eq c C q hc3 hC hq hc t (by linarith) hu
  have hD : 0<firstOddResonance-t := sub_pos.mpr hu
  have hC0 : 0≤3/(firstOddResonance-t) := by positivity
  change ‖f t‖≤3/(firstOddResonance-t)*‖G t‖
  rw [wiener_norm_eq,wiener_norm_eq,←tsum_mul_left]
  apply Summable.tsum_le_tsum
  · intro n
    by_cases hn : n%2=1
    · have h := mul_le_mul_of_nonneg_right (real_resonance_denominator_lower t ht hu n hn) (norm_nonneg (f t n))
      rw [←norm_mul,he n] at h
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hD).mpr
      change (firstOddResonance-t)/3*‖f t n‖≤‖G t n‖ at h
      nlinarith
    · rw [ho n hn,norm_zero]
      positivity
  · exact wiener_summable _
  · exact (wiener_summable _).mul_left _

end KGActual
#print axioms KGActual.actual_real_resonance_inverse_bound
