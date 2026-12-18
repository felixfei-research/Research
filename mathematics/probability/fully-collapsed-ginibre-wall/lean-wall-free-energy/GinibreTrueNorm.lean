import GinibreDiskMoments
import GinibreTraceApprox
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

open Matrix NormedSpace MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace GinibreWall

theorem exp_norm_le_scalar (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (R : ℝ) (hR : ‖A‖ ≤ R) : ‖exp ℂ A‖ ≤ Real.exp R := by
  have hg := exp_taylor_tail_norm n 0 hn A R hR
  have hr : scalarTaylorTail R 0 = Real.exp R := by
    rw [Real.exp_eq_exp_ℝ,exp_eq_tsum]
    simp [scalarTaylorTail,div_eq_mul_inv,mul_comm,smul_eq_mul]
  simpa [hr] using hg

theorem hermite_exp_norm_le (n : ℕ) (hn : 0 < n) (u : ℝ) :
    ‖poly n (coeff u)‖ ≤ Real.exp (|u| * Real.sqrt 2) := by
  rw [poly_eq_exp]
  apply exp_norm_le_scalar n hn
  rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (shift_norm_bound n) (abs_nonneg _)

theorem hermite_tay_norm_le (n m : ℕ) (hn : 0 < n) (u : ℝ) :
    ‖tay n m u‖ ≤ Real.exp (|u| * Real.sqrt 2) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let R := |u| * Real.sqrt 2
  have hR : 0 ≤ R := by positivity
  have hterm (k : Fin m) : ‖coeff u k.val • shift n ^ k.val‖ ≤ R^k.val/(k.val.factorial:ℝ) := by
    rw [norm_smul,coeff_norm,mul_pow,div_eq_mul_inv,div_eq_mul_inv]
    calc
      _ ≤ (|u| ^ k.val * (k.val.factorial:ℝ)⁻¹) * (Real.sqrt 2)^k.val :=
        mul_le_mul_of_nonneg_left ((norm_pow_le _ _).trans
          (pow_le_pow_left₀ (norm_nonneg _) (shift_norm_bound n) _)) (by positivity)
      _ = _ := by ring
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => hterm k))).trans (by
    rw [Fin.sum_univ_eq_sum_range (fun k => R^k/(k.factorial:ℝ))]
    have he : (∑' k : ℕ, R^k/(k.factorial:ℝ)) = Real.exp R := by
      rw [Real.exp_eq_exp_ℝ,exp_eq_tsum]
      congr 1
      funext k
      simp [div_eq_mul_inv,mul_comm,smul_eq_mul]
    rw [← he]
    exact (scalarTaylor_summable R hR).sum_le_tsum _ (fun k _ => by positivity))

theorem hermite_gram_approx (n m : ℕ) (hn : 0 < n) (u L : ℝ) (hu : |u| ≤ L) :
    ‖(poly n (coeff u)).conjTranspose * poly n (coeff u) -
      (tay n m u).conjTranspose * tay n m u‖ ≤
      (2*Real.exp (L*Real.sqrt 2)) * scalarTaylorTail (L*Real.sqrt 2) m := by
  let X := poly n (coeff u)
  let Y := tay n m u
  let B := Real.exp (L*Real.sqrt 2)
  let E := scalarTaylorTail (L*Real.sqrt 2) m
  have hx : ‖X‖ ≤ B := (hermite_exp_norm_le n hn u).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)))
  have hy : ‖Y‖ ≤ B := (hermite_tay_norm_le n m hn u).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)))
  have hxy : ‖X-Y‖ ≤ E := by
    unfold Y tay
    rw [Fin.sum_univ_eq_sum_range (fun k => coeff u k • shift n ^ k)]
    exact hermite_exp_uniform_tail n m hn u L hu
  have hE : 0 ≤ E := (norm_nonneg _).trans hxy
  change ‖Xᴴ * X - Yᴴ * Y‖ ≤ (2*B)*E
  have he : Xᴴ * X - Yᴴ * Y = (Xᴴ-Yᴴ)*X+Yᴴ*(X-Y) := by noncomm_ring
  rw [he,← Matrix.conjTranspose_sub]
  calc
    _ ≤ ‖(X-Y)ᴴ * X‖ + ‖Yᴴ * (X-Y)‖ := norm_add_le _ _
    _ ≤ E*B+B*E := add_le_add
      ((Matrix.l2_opNorm_mul _ _).trans (by rw [Matrix.l2_opNorm_conjTranspose]; gcongr))
      ((Matrix.l2_opNorm_mul _ _).trans (by rw [Matrix.l2_opNorm_conjTranspose]; gcongr))
    _ = _ := by ring

#print axioms hermite_gram_approx
end GinibreWall
