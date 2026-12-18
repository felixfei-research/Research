import LLLPrincipalPoisson

open MeasureTheory
open scoped FourierTransform
namespace LLLCharge
noncomputable section

def frequencyConstant (k : ℕ) : ℝ := ∑' u : ℤ, |(u:ℝ)|^(-(k:ℝ))

theorem pair_fourier_zero (j l : ℕ) :
    𝓕 (pairFn j l) 0 = if j=l then 1 else 0 := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul,pairFn]
  rw [integral_complex_ofReal,oscillator_orthonormal]
  split <;> simp

theorem actual_principal_grid_quadrature {k j l N : ℕ} (hk : 2≤k)
    (hj : j+k≤N) (hl : l+k≤N) {a : ℝ} (ha : 0<a) :
    ‖(a : ℂ)*(∑' u : ℤ, pairFn j l (a*u)) - (if j=l then 1 else 0)‖ ≤
      pairIntegralBound k N/(2*Real.pi)^k*a^k*frequencyConstant k := by
  rw [actual_principal_grid_poisson j l ha,← pair_fourier_zero]
  let f := fun u : ℤ => 𝓕 (pairFn j l) (u/a)
  let g := fun u : ℤ => |(u:ℝ)|^(-(k:ℝ))
  let C := pairIntegralBound k N/(2*Real.pi)^k*a^k
  let I := {u : ℤ // u ∉ ({0} : Finset ℤ)}
  have hC : 0≤C := by
    dsimp [C,pairIntegralBound]
    positivity
  have H (u : I) : ‖f u.val‖ ≤ C*g u.val := by
    have hu : u.val ≠ 0 := by simpa [I] using u.property
    have huc : (u.val:ℝ) ≠ 0 := by exact_mod_cast hu
    have E := inverse_frequency_bound hj hl (div_ne_zero huc ha.ne')
    refine E.trans_eq ?_
    dsimp [C,f,g]
    simp only [abs_div,abs_of_pos ha]
    rw [Real.rpow_neg (abs_nonneg (u.val:ℝ)), Real.rpow_neg (by positivity : 0≤|(u.val:ℝ)|/a)]
    simp only [Real.rpow_natCast,div_pow,inv_div]
    ring
  have hg : Summable g := Real.summable_abs_int_rpow (by exact_mod_cast (show 1<k by omega))
  have hn : Summable fun u : I => ‖f u.val‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) H
      ((show Summable (fun u : I => g u.val) from hg.subtype _).mul_left C)
  have hfull : Summable f := by
    have S := pair_dilated_ft_summable j l ha
    simp_rw [actual_fourier_dilate _ ha] at S
    exact (summable_mul_left_iff (inv_ne_zero (by exact_mod_cast ha.ne'))).mp S
  have HS := hfull.sum_add_tsum_subtype_compl ({0} : Finset ℤ)
  simp only [Finset.sum_singleton] at HS
  have E : (∑' u : ℤ, f u) - 𝓕 (pairFn j l) 0 = ∑' u : I, f u.val := by
    rw [← HS,show f 0 = 𝓕 (pairFn j l) 0 by simp [f], add_sub_cancel_left]
  rw [E]
  have J := hn.tsum_le_tsum H ((show Summable (fun u : I => g u.val) from hg.subtype _).mul_left C)
  rw [tsum_mul_left] at J
  have Hs : (∑' u : I, g u.val) ≤ ∑' u : ℤ, g u :=
    Summable.tsum_subtype_le g {u : ℤ | u ∉ ({0} : Finset ℤ)}
      (fun _ => Real.rpow_nonneg (abs_nonneg _) _) hg
  exact (norm_tsum_le_tsum_norm hn).trans (J.trans (mul_le_mul_of_nonneg_left Hs hC))

#print axioms actual_principal_grid_quadrature
end
end LLLCharge
