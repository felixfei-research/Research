import GinibreBulkKernelStrong
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

open MeasureTheory Filter Set Real Complex
open scoped SchwartzMap ENNReal InnerProductSpace ComplexConjugate Topology Real FourierTransform

namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1800000

def bulkGaussWidth (δ : ℝ) : ℝ := δ^2/(2*π)

lemma bulkGaussWidth_pos (δ : ℝ) (hδ : 0 < δ) : 0 < bulkGaussWidth δ := by
  unfold bulkGaussWidth
  positivity

def bulkGaussianMean (v δ : ℝ) (hδ : 0 < δ) : 𝓢(ℝ, ℂ) :=
  (((δ * bulkNormFactor (bulkGaussWidth δ) 0)⁻¹ : ℝ) : ℂ) •
    bulkPhysicalSchwartz (bulkGaussWidth δ) (bulkGaussWidth_pos δ hδ)
      (-v/bulkGaussWidth δ) 0

lemma bulkGaussianMean_apply (v δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    bulkGaussianMean v δ hδ x = (((δ⁻¹ * Real.exp (-π * ((x-v)/δ)^2)) : ℝ) : ℂ) := by
  let N := bulkGaussWidth δ
  have hN : 0 < N := bulkGaussWidth_pos δ hδ
  have hnf : 0 < bulkNormFactor N 0 := by
    unfold bulkNormFactor
    have hw := wallNorm_pos N hN 0
    positivity
  have hg := congrFun (bulkPhysicalSchwartz_value_raw N hN (-v/N) 0) x
  unfold bulkGaussianMean
  change ((((δ * bulkNormFactor N 0)⁻¹ : ℝ) : ℂ) • bulkPhysicalSchwartz N hN (-v/N) 0) x = _
  rw [SchwartzMap.smul_apply, hg, smul_eq_mul, ← Complex.ofReal_mul]
  congr 1
  unfold bulkRawMode bulkChartGaussian bulkChart
  simp only [herm, Polynomial.eval_one,one_mul]
  have hq : -N * (-v/N+x/N)^2 / 2 = -π*((x-v)/δ)^2 := by
    unfold N bulkGaussWidth
    field_simp [hδ.ne',Real.pi_ne_zero]
    <;> ring
  rw [hq,mul_inv,mul_assoc,← mul_assoc (bulkNormFactor N 0)⁻¹,
    inv_mul_cancel₀ hnf.ne',one_mul]

lemma bulkGaussianMean_fourier (v δ : ℝ) (hδ : 0 < δ) (p : ℝ) :
    (𝓕 (bulkGaussianMean v δ hδ : ℝ → ℂ)) p =
      Complex.exp (-(π:ℂ)*(δ*p)^2 - (2*π*v*p:ℝ)*Complex.I) := by
  rw [fourierIntegral_real_eq_integral_exp_smul]
  have hrewrite (x : ℝ) :
      Complex.exp (↑(-2*π*x*p) * Complex.I) • bulkGaussianMean v δ hδ x =
      (δ⁻¹:ℂ) * (Complex.exp (Complex.I * (↑(-2*π*p):ℂ) * (x-v)) *
        Complex.exp (-(π:ℂ)/(δ:ℂ)^2*(x-v)^2)) *
        Complex.exp (↑(-2*π*v*p)*Complex.I) := by
    rw [bulkGaussianMean_apply,smul_eq_mul]
    push_cast
    have harg : (-(π:ℂ) * (((x:ℂ)-v)/δ)^2) = -(π:ℂ)/(δ:ℂ)^2*((x:ℂ)-v)^2 := by
      rw [div_pow]; ring
    rw [harg]
    rw [mul_left_comm (Complex.exp _) ((δ:ℂ)⁻¹)]
    simp only [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hrewrite, mul_assoc (δ⁻¹:ℂ), integral_const_mul, integral_mul_const]
  simp only [← Complex.ofReal_sub]
  rw [integral_sub_right_eq_self (fun (x : ℝ) =>
    Complex.exp (Complex.I * ↑(-2*π*p) * x) * Complex.exp (-(π:ℂ)/(δ:ℂ)^2*x^2)) v]
  let b : ℂ := ((π/δ^2 : ℝ):ℂ)
  have hb : 0 < b.re := by unfold b; rw [Complex.ofReal_re]; exact div_pos Real.pi_pos (sq_pos_of_pos hδ)
  have h := fourierIntegral_gaussian hb (↑(-2*π*p))
  have hb' : -(π:ℂ)/(δ:ℂ)^2 = -b := by unfold b; push_cast; ring
  rw [hb',h]
  have hroot : ((π:ℂ)/b)^(1/2:ℂ) = δ := by
    have hbq : (π:ℂ)/b = (δ:ℂ)^2 := by
      unfold b
      push_cast
      field_simp [show (δ:ℂ) ≠ 0 by exact_mod_cast hδ.ne', show (π:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
    rw [hbq,← Complex.ofReal_pow]
    have hC : (1/2:ℂ) = (((1/2):ℝ):ℂ) := by norm_num
    rw [hC,← Complex.ofReal_cpow (sq_nonneg _),← Real.sqrt_eq_rpow,Real.sqrt_sq hδ.le]
  have hpow : -(↑(-2*π*p):ℂ)^2/(4*b) = -(π:ℂ)*(δ*p)^2 := by
    unfold b
    push_cast
    field_simp [show (δ:ℂ) ≠ 0 by exact_mod_cast hδ.ne',show (π:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
    <;> ring
  have hcancel (z : ℂ) : (δ:ℂ)⁻¹*((δ:ℂ)*z) = z := by
    rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hδ.ne'),one_mul]
  rw [hroot,hpow,mul_assoc (δ:ℂ),hcancel,← Complex.exp_add]
  congr 1
  push_cast
  ring

#print axioms bulkGaussianMean_fourier

end
end GinibreWall
