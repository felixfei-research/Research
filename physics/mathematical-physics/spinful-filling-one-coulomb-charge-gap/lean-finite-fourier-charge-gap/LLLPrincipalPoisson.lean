import LLLPoissonScale
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

open MeasureTheory Asymptotics Filter
open scoped FourierTransform Topology
namespace LLLCharge
noncomputable section

theorem inverse_frequency_bound {k j l N : ℕ} (hj : j+k≤N) (hl : l+k≤N)
    {u : ℝ} (hu : u≠0) :
    ‖𝓕 (pairFn j l) u‖ ≤ pairIntegralBound k N / (2*Real.pi)^k * |u|^(-(k:ℝ)) := by
  have H := actual_pair_fourier_decay hj hl u
  have hab : 0 < |u| := abs_pos.mpr hu
  rw [Real.rpow_neg hab.le, Real.rpow_natCast, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hab _)).mpr
  apply (le_div_iff₀ (pow_pos (by positivity : (0:ℝ)<2*Real.pi) _)).mpr
  rw [mul_pow] at H
  convert H using 1 <;> ring

theorem pair_scaled_spatial_bigO (j l : ℕ) {a : ℝ} (ha : 0<a) :
    (fun x : ℝ => pairFn j l (a*x)) =O[cocompact ℝ] (fun x => |x|^(-2:ℝ)) := by
  let N := j+l
  let C := (oscEnvelopeConstant N)^2
  let B := (2*oscEnvelopeRate N)*a^2
  have hB : 0<B := by dsimp [B,oscEnvelopeRate]; positivity
  have H := isLittleO_exp_neg_mul_sq_cocompact (a := (B : ℂ)) (by simpa using hB)
  have H' : (fun x : ℝ => pairFn j l (a*x)) =O[cocompact ℝ]
      (fun x : ℝ => Complex.exp (-(B : ℂ)*(x : ℂ)^2)) := by
    apply IsBigO.of_bound C
    filter_upwards with x
    have Hx := pair_derivative_norm_bound (k := 0) (j := j) (l := l) (N := N)
      (by dsimp [N]; omega) (by dsimp [N]; omega) (a*x)
    rw [iteratedDeriv_zero] at Hx
    unfold pairBound at Hx
    simp only [pow_zero,one_mul] at Hx
    rw [Complex.norm_exp]
    convert Hx using 2
    · dsimp [C,B]
      rw [← Complex.ofReal_pow]
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      congr 1
      ring

  exact H'.trans (H (-2)).isBigO

theorem pair_dilated_ft_summable (j l : ℕ) {a : ℝ} (ha : 0<a) :
    Summable (fun u : ℤ => 𝓕 (fun x : ℝ => pairFn j l (a*x)) u) := by
  let N := j+l+2
  have H : (fun u : ℤ => 𝓕 (fun x : ℝ => pairFn j l (a*x)) u) =O[cofinite]
      (fun u : ℤ => |(u:ℝ)|^(-2:ℝ)) := by
    apply IsBigO.of_bound (a⁻¹*(pairIntegralBound 2 N/(2*Real.pi)^2)*a^2)
    filter_upwards [eventually_cofinite_ne (0:ℤ)] with u hu
    have huc : (u:ℝ) ≠ 0 := by exact_mod_cast hu
    rw [actual_fourier_dilate _ ha,norm_mul, norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ha]
    have E := inverse_frequency_bound (k := 2) (j := j) (l := l) (N := N)
      (by dsimp [N]; omega) (by dsimp [N]; omega) (div_ne_zero huc ha.ne')
    norm_num at E
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    refine (mul_le_mul_of_nonneg_left E (inv_nonneg.mpr ha.le)).trans_eq ?_
    rw [abs_div,abs_of_pos ha]
    norm_num
    have hpos : |(u:ℝ)| ≠ 0 := (abs_pos.mpr huc).ne'
    field_simp
  exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2)) H

/-- Exact Poisson identity for the genuine complete principal sample grid.
The frequency-zero term is the continuous Hermite inner product. -/
theorem actual_principal_grid_poisson (j l : ℕ) {a : ℝ} (ha : 0<a) :
    (a : ℂ) * (∑' m : ℤ, pairFn j l (a*m)) =
      ∑' m : ℤ, 𝓕 (pairFn j l) (m/a) := by
  have hcont : Continuous (fun x : ℝ => pairFn j l (a*x)) :=
    (pair_contDiff j l 1).continuous.comp (continuous_const.mul continuous_id)
  have H := Real.tsum_eq_tsum_fourierIntegral_of_rpow_decay_of_summable hcont
    (by norm_num : (1:ℝ)<2) (pair_scaled_spatial_bigO j l ha)
    (pair_dilated_ft_summable j l ha) 0
  simp only [zero_add,show ((0:ℝ) : UnitAddCircle)=0 by rfl,fourier_eval_zero,mul_one] at H
  simp_rw [actual_fourier_dilate _ ha] at H
  rw [H,tsum_mul_left,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast ha.ne'),one_mul]

#print axioms actual_principal_grid_poisson
end
end LLLCharge
