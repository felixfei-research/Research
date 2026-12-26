import KleinGordonDiskRaySource

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

/-- Radial distance to the first resonant circle gives a uniform inverse
bound, including complex directions arbitrarily close to the real axis. -/
theorem complex_disk_resonance_denominator_lower (z : ℂ) (hz : 1≤‖z‖) (hu : ‖z‖<firstOddResonance)
    (n : ℤ) (hn : n%2=1) :
    (firstOddResonance-‖z‖)/3≤‖z^2-((n:ℂ)^2-1)‖ := by
  have hμ := firstOddResonance_range
  have hμ2 := firstOddResonance_sq
  rcases odd_lambda_gap n hn with h|h
  · have h' : (n:ℂ)^2-1=0 := by exact_mod_cast h
    rw [h',sub_zero,norm_pow]
    nlinarith [mul_nonneg (show 0≤‖z‖-1 by linarith) (show 0≤‖z‖+1 by positivity)]
  · have he : ((n:ℝ)^2-1 : ℝ) = ‖(n:ℂ)^2-1‖ := by
      rw [show (n:ℂ)^2-1=(((n:ℝ)^2-1:ℝ):ℂ) by push_cast;rfl,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤(n:ℝ)^2-1)]
    have hd := norm_sub_norm_le ((n:ℂ)^2-1) (z^2)
    rw [←he,norm_pow,norm_sub_rev] at hd
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.le) (show 0≤firstOddResonance+‖z‖-1 by linarith)]

theorem actual_complex_disk_resonance_inverse_bound (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p : ℂ) (hp0 : p≠0)
    (t : ℝ) (ht : 0<t) (htp : 1≤‖p‖*t) (hu : ‖p‖*t<firstOddResonance) :
    let f := complexDiskRayField c C q hc3 hC hq hc p
    ‖f t‖≤3/(firstOddResonance-‖p‖*t)*‖rayNonlinear (shiftedOddCoefficient c) f t‖ := by
  let f := complexDiskRayField c C q hc3 hC hq hc p
  let G := rayNonlinear (shiftedOddCoefficient c) f
  obtain ⟨ho,_,he⟩ := complex_disk_ray_mode_eq c C q hc3 hC hq hc p hp0 t ht hu
  let z := (t:ℂ)*p
  have hz : ‖z‖=‖p‖*t := by simp [z,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,mul_comm]
  have hD : 0<firstOddResonance-‖p‖*t := sub_pos.mpr hu
  have hC0 : 0≤3/(firstOddResonance-‖p‖*t) := by positivity
  change ‖f t‖≤3/(firstOddResonance-‖p‖*t)*‖G t‖
  rw [wiener_norm_eq,wiener_norm_eq,←tsum_mul_left]
  apply Summable.tsum_le_tsum
  · intro n
    by_cases hn : n%2=1
    · have h := mul_le_mul_of_nonneg_right (complex_disk_resonance_denominator_lower z (hz.symm ▸ htp) (hz.symm ▸ hu) n hn) (norm_nonneg (f t n))
      rw [hz,←norm_mul,he n] at h
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hD).mpr
      change (firstOddResonance-‖p‖*t)/3*‖f t n‖≤‖G t n‖ at h
      nlinarith
    · rw [ho n hn,norm_zero]
      positivity
  · exact wiener_summable _
  · exact (wiener_summable _).mul_left _

end KGActual
#print axioms KGActual.actual_complex_disk_resonance_inverse_bound
