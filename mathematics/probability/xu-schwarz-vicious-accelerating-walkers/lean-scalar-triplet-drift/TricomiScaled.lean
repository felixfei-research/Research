import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open Real Set MeasureTheory
noncomputable section
namespace XuSchwarz

/-- Euler integral for Tricomi U, with the Gamma normalization included. -/
def tricomi (a c z : ℝ) : ℝ :=
  (∫ x in Ioi (0:ℝ), exp (-z*x) * x^(a-1) * (1+x)^c) / Gamma a

/-- The scale parameter is the reciprocal of the Tricomi argument. -/
def scaledU (a c q : ℝ) : ℝ :=
  (∫ x in Ioi (0:ℝ), exp (-x) * x^(a-1) * (1+q*x)^c) / Gamma a

theorem tricomi_rescale (a c : ℝ) {z : ℝ} (hz : 0<z) :
    tricomi a c z = z^(-a) * scaledU a c z⁻¹ := by
  have hh := integral_comp_mul_left_Ioi
    (fun x : ℝ => exp (-x) * x^(a-1) * (1+z⁻¹*x)^c) 0 hz
  rw [mul_zero,smul_eq_mul] at hh
  have pointwise (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      exp (-(z*x)) * (z*x)^(a-1) * (1+z⁻¹*(z*x))^c =
        z^(a-1) * (exp (-z*x) * x^(a-1) * (1+x)^c) := by
    change 0 < x at hx
    rw [mul_rpow hz.le hx.le, inv_mul_cancel_left₀ hz.ne', show -(z*x) = -z*x by ring]
    ring
  have hs := setIntegral_congr_fun (μ := volume) measurableSet_Ioi pointwise
  rw [integral_const_mul] at hs
  change (∫ x in Ioi (0:ℝ), exp (-(z*x)) * (z*x)^(a-1) * (1+z⁻¹*(z*x))^c) = _ at hh
  rw [hs] at hh
  have hpow : z^(-a)*z^(a-1) = z⁻¹ := by
    rw [← rpow_add hz]
    have he : -a + (a-1) = -1 := by ring
    rw [he,rpow_neg_one]
  have hres := congrArg (fun y : ℝ => z^(-a) * z * y) hh
  have hcancel : z^(-a)*z*z^(a-1) = 1 := by
    rw [show z^(-a)*z*z^(a-1) = z*(z^(-a)*z^(a-1)) by ring,hpow,mul_inv_cancel₀ hz.ne']
  dsimp only at hres
  rw [← mul_assoc (z^(-a)*z),hcancel,one_mul] at hres
  rw [mul_assoc (z^(-a)), ← mul_assoc z z⁻¹, mul_inv_cancel₀ hz.ne',one_mul] at hres
  unfold tricomi scaledU
  rw [hres]
  ring

theorem scaledU_zero (a c : ℝ) (ha : 0<a) : scaledU a c 0 = 1 := by
  unfold scaledU
  simp only [zero_mul,add_zero,one_rpow,mul_one]
  rw [← Gamma_eq_integral ha]
  exact div_self (Gamma_pos_of_pos ha).ne'

end XuSchwarz
