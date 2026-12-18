import GinibreWall
import LLLCharacteristic

open MeasureTheory Polynomial
namespace LLLCharge
noncomputable section

def oscillatorNorm (n : ℕ) : ℝ := Real.sqrt (Real.sqrt Real.pi * (n.factorial : ℝ) / 2^n)

def oscillator (n : ℕ) (x : ℝ) : ℝ :=
  GinibreWall.pN 1 n x * Real.exp (-x^2/2) / oscillatorNorm n

theorem oscillatorNorm_pos (n : ℕ) : 0 < oscillatorNorm n := by
  unfold oscillatorNorm
  positivity

theorem oscillator_orthonormal (j k : ℕ) :
    (∫ x : ℝ, oscillator j x * oscillator k x) = if j=k then 1 else 0 := by
  have E (x : ℝ) : oscillator j x * oscillator k x =
      (oscillatorNorm j * oscillatorNorm k)⁻¹ *
      (GinibreWall.pN 1 j x * GinibreWall.pN 1 k x * Real.exp (-x^2)) := by
    unfold oscillator
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    have H : Real.exp (-x^2/2) * Real.exp (-x^2/2) = Real.exp (-x^2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = (oscillatorNorm j)⁻¹ * (oscillatorNorm k)⁻¹ *
        (GinibreWall.pN 1 j x * GinibreWall.pN 1 k x *
          (Real.exp (-x^2/2) * Real.exp (-x^2/2))) := by ring
      _ = _ := by rw [H]
  simp_rw [E,integral_const_mul]
  have Horth := GinibreWall.pN_orthog 1 (by norm_num) j k
  simp only [neg_one_mul] at Horth
  rw [Horth]
  by_cases h : j=k
  · subst j
    simp only [if_true]
    rw [GinibreWall.normalization 1 (by norm_num)]
    simp only [one_pow, mul_one, Real.sqrt_one]
    have H : (oscillatorNorm k)^2 = Real.sqrt Real.pi * (k.factorial : ℝ) / 2^k := by
      unfold oscillatorNorm
      apply Real.sq_sqrt
      positivity
    rw [← H, pow_two, inv_mul_cancel₀ (mul_ne_zero (oscillatorNorm_pos k).ne'
      (oscillatorNorm_pos k).ne')]
  · simp [h]

#print axioms oscillator_orthonormal
end
end LLLCharge
