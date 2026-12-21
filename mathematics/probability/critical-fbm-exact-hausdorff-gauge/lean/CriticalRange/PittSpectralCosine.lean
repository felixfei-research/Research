import CriticalRange.PittSpectralEnvelope
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Actual isotropic increment kernel and signed cosine polarization

This file does not assume the fBM spectral representation. It proves that
the explicit increment integrand is integrable, and the exact pointwise
finite signed quadratic identity that will be normalized later.
-/

open Set Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace CriticalRange
noncomputable section

def pittSpectralAngle {N : ℕ} (t ξ : PittSpectralSpace N) : ℝ :=
  (2 * Real.pi) * inner ℝ t ξ

def pittSpectralPhase {N : ℕ} (t ξ : PittSpectralSpace N) : ℂ :=
  Complex.exp ((pittSpectralAngle t ξ : ℂ) * Complex.I)

def pittSpectralCosIncrement {N : ℕ} (t ξ : PittSpectralSpace N) : ℝ :=
  2 * (1 - Real.cos (pittSpectralAngle t ξ))

def pittSpectralCosKernel {N : ℕ} (H : ℝ) (t ξ : PittSpectralSpace N) : ℝ :=
  pittSpectralCosIncrement t ξ * pittSpectralWeight N H ‖ξ‖

theorem pitt_spectral_angle_sub_left {N : ℕ} (s t ξ : PittSpectralSpace N) :
    pittSpectralAngle (s - t) ξ = pittSpectralAngle s ξ - pittSpectralAngle t ξ := by
  simp only [pittSpectralAngle, inner_sub_left, mul_sub]

theorem pitt_spectral_cosIncrement_nonneg {N : ℕ} (t ξ : PittSpectralSpace N) :
    0 ≤ pittSpectralCosIncrement t ξ :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))

theorem pitt_spectral_cosKernel_nonneg {N : ℕ} (H : ℝ) (t ξ : PittSpectralSpace N) :
    0 ≤ pittSpectralCosKernel H t ξ :=
  mul_nonneg (pitt_spectral_cosIncrement_nonneg t ξ)
    (pitt_spectral_weight_nonneg N H (norm_nonneg ξ))

private theorem pitt_twice_one_sub_cos_le_sq (x : ℝ) :
    2 * (1 - Real.cos x) ≤ x ^ (2 : ℕ) := by
  have hs : Real.sin (x / 2) ^ (2 : ℕ) ≤ (x / 2) ^ (2 : ℕ) := by
    have h := pow_le_pow_left₀ (abs_nonneg (Real.sin (x / 2)))
      (Real.abs_sin_le_abs (x := x / 2)) (2 : ℕ)
    simpa only [sq_abs] using h
  have hc : Real.cos x = Real.cos (x / 2)^2 - Real.sin (x / 2)^2 := by
    calc
      Real.cos x = Real.cos (2 * (x / 2)) := by
        rw [show (2 : ℝ) * (x / 2) = x by ring]
      _ = _ := Real.cos_two_mul' (x / 2)
  rw [hc]
  nlinarith only [hs, Real.sin_sq_add_cos_sq (x / 2)]

theorem pitt_spectral_cosIncrement_dominated {N : ℕ} (t ξ : PittSpectralSpace N) :
    pittSpectralCosIncrement t ξ ≤
      (4 + ((2 * Real.pi) * ‖t‖)^2) * min (‖ξ‖^2) 1 := by
  have hp : 0 ≤ (2 * Real.pi : ℝ) := mul_nonneg (by norm_num) Real.pi_pos.le
  have hang : pittSpectralAngle t ξ ^ (2 : ℕ) ≤ ((2 * Real.pi) * ‖t‖)^2 * ‖ξ‖^2 := by
    have hh := pow_le_pow_left₀ (mul_nonneg hp (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm t ξ) hp) (2 : ℕ)
    simpa only [pittSpectralAngle, mul_pow, sq_abs, mul_assoc] using hh
  by_cases hr : ‖ξ‖ ≤ 1
  · have hsq : ‖ξ‖ ^ (2 : ℕ) ≤ (1 : ℝ) := by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg ξ) hr (2 : ℕ)
    rw [min_eq_left hsq]
    calc
      _ ≤ ((2 * Real.pi) * ‖t‖)^2 * ‖ξ‖^2 :=
        (pitt_twice_one_sub_cos_le_sq _).trans hang
      _ ≤ (4 + ((2 * Real.pi) * ‖t‖)^2) * ‖ξ‖^2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · have hsq : (1 : ℝ) ≤ ‖ξ‖ ^ (2 : ℕ) := one_le_pow₀ (lt_of_not_ge hr).le
    rw [min_eq_right hsq, mul_one]
    have hc := Real.neg_one_le_cos (pittSpectralAngle t ξ)
    unfold pittSpectralCosIncrement
    nlinarith only [hc, sq_nonneg ((2 * Real.pi) * ‖t‖)]

theorem pitt_spectral_cosIncrement_continuous {N : ℕ} (t : PittSpectralSpace N) :
    Continuous (pittSpectralCosIncrement t) := by
  have ha : Continuous (pittSpectralAngle t) :=
    continuous_const.mul (continuous_const.inner continuous_id)
  exact continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp ha))

theorem pitt_spectral_weight_norm_measurable {N : ℕ} {H : ℝ} (hH : 0 < H) :
    Measurable (fun ξ : PittSpectralSpace N => pittSpectralWeight N H ‖ξ‖) := by
  classical
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have he : -(N : ℝ) - 2 * H ≠ 0 := by linarith
  have hform :
      (fun ξ : PittSpectralSpace N => pittSpectralWeight N H ‖ξ‖) =
      fun ξ => if ξ = 0 then 0 else Real.exp (Real.log ‖ξ‖ * (-(N : ℝ) - 2 * H)) := by
    funext ξ
    unfold pittSpectralWeight
    split_ifs with hξ
    · subst ξ
      rw [norm_zero, Real.zero_rpow he]
    · exact Real.rpow_def_of_pos (norm_pos_iff.2 hξ) _
  rw [hform]
  exact Measurable.ite (measurableSet_singleton (0 : PittSpectralSpace N)) measurable_const
    (Real.measurable_exp.comp ((Real.measurable_log.comp measurable_norm).mul measurable_const))

theorem pitt_spectral_cosKernel_integrable {N : ℕ} (hN : 0 < N)
    {H : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1) (t : PittSpectralSpace N) :
    Integrable (pittSpectralCosKernel H t) (volume : Measure (PittSpectralSpace N)) := by
  let C : ℝ := 4 + ((2 * Real.pi) * ‖t‖)^2
  have hf : Measurable (pittSpectralCosKernel H t) :=
    (pitt_spectral_cosIncrement_continuous t).measurable.mul (pitt_spectral_weight_norm_measurable hH₀)
  refine ((pitt_spectral_envelope_integrable hN hH₀ hH₁).const_mul C).mono'
    hf.aestronglyMeasurable (Eventually.of_forall (fun ξ => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (pitt_spectral_cosKernel_nonneg H t ξ)]
  change pittSpectralCosIncrement t ξ * pittSpectralWeight N H ‖ξ‖ ≤
    C * (min (‖ξ‖^2) 1 * pittSpectralWeight N H ‖ξ‖)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pitt_spectral_cosIncrement_dominated t ξ)
    (pitt_spectral_weight_nonneg N H (norm_nonneg ξ))

/-- Actual signed finite Fourier combination; the subtraction of the
origin is retained for every coefficient. -/
def pittSpectralResidual {N : ℕ} {J : Type*} [Fintype J]
    (u : J → PittSpectralSpace N) (a : J → ℝ) (ξ : PittSpectralSpace N) : ℂ :=
  ∑ j, (a j : ℂ) * (pittSpectralPhase (u j) ξ - 1)

/-- Pointwise signed polarization with the literal one-half factor.
It is an equality for arbitrary real coefficients, not an estimate for
each marginal or a determinant bound. -/
theorem pitt_spectral_residual_cosine_polarization {N : ℕ}
    {J : Type*} [Fintype J] (u : J → PittSpectralSpace N) (a : J → ℝ)
    (ξ : PittSpectralSpace N) :
    ‖pittSpectralResidual u a ξ‖^2 =
      ∑ i, ∑ j, a i * a j *
        ((pittSpectralCosIncrement (u i) ξ + pittSpectralCosIncrement (u j) ξ -
          pittSpectralCosIncrement (u i - u j) ξ) / 2) := by
  classical
  let R : J → ℝ := fun j => a j * (Real.cos (pittSpectralAngle (u j) ξ) - 1)
  let I : J → ℝ := fun j => a j * Real.sin (pittSpectralAngle (u j) ξ)
  have hR : (pittSpectralResidual u a ξ).re = ∑ j, R j := by
    unfold pittSpectralResidual
    change Complex.reAddGroupHom (∑ j, (a j : ℂ) * (pittSpectralPhase (u j) ξ - 1)) = _
    rw [map_sum]
    simp only [Complex.coe_reAddGroupHom, R, pittSpectralPhase, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have hI : (pittSpectralResidual u a ξ).im = ∑ j, I j := by
    unfold pittSpectralResidual
    change Complex.imAddGroupHom (∑ j, (a j : ℂ) * (pittSpectralPhase (u j) ξ - 1)) = _
    rw [map_sum]
    simp only [Complex.coe_imAddGroupHom, I, pittSpectralPhase, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, sub_zero]
  rw [Complex.sq_norm, Complex.normSq_apply, hR, hI, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp only [R, I, pittSpectralCosIncrement, pitt_spectral_angle_sub_left, Real.cos_sub]
  ring

end
end CriticalRange
