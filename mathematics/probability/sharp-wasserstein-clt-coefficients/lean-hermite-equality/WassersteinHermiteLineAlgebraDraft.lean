import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Polynomial
noncomputable section
namespace WassersteinHermite

set_option maxHeartbeats 1600000 in
theorem depressed_cubic_from_quartic_gradient
    (B C a b c d : ℝ)
    (h : ∀ t : ℝ,
      3*(t^3+B*t+C)*(4*t^3+3*a*t^2+2*b*t+c) =
        4*(t^4+a*t^3+b*t^2+c*t+d)*(3*t^2+B)) :
    B=0 ∧ C=0 := by
  let P : ℝ[X] :=
    Polynomial.C (-3*a)*X^5 + Polynomial.C (8*B-6*b)*X^4 +
    Polynomial.C (5*a*B-9*c+12*C)*X^3 +
    Polynomial.C (2*b*B+9*a*C-12*d)*X^2 +
    Polynomial.C (6*b*C-c*B)*X + Polynomial.C (3*c*C-4*B*d)
  have hP : P=0 := by
    apply Polynomial.funext
    intro t
    have he :
        (3*(t^3+B*t+C)*(4*t^3+3*a*t^2+2*b*t+c) -
          4*(t^4+a*t^3+b*t^2+c*t+d)*(3*t^2+B)) = P.eval t := by
      dsimp [P]
      simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X]
      ring
    rw [← he,h,sub_self,eval_zero]
  have eq (n : ℕ) : P.coeff n=0 := by rw [hP,coeff_zero]
  have e5 : -3*a=0 := by
    have he := eq 5
    simp only [P,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at he
    norm_num at he ⊢
    exact he
  have e4 : 8*B-6*b=0 := by
    have he := eq 4
    simp only [P,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at he
    norm_num at he ⊢
    exact he
  have e3 : 5*a*B-9*c+12*C=0 := by
    have he := eq 3
    simp only [P,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at he
    norm_num at he ⊢
    exact he
  have e2 : 2*b*B+9*a*C-12*d=0 := by
    have he := eq 2
    simp only [P,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at he
    norm_num at he ⊢
    exact he
  have e1 : 6*b*C-c*B=0 := by
    have he := eq 1
    simp only [P,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at he
    norm_num at he ⊢
    exact he
  have e0 : 3*c*C-4*B*d=0 := by
    have he := eq 0
    simp only [P,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at he
    norm_num at he ⊢
    exact he
  have ha : a=0 := by linarith
  have hb : b=(4/3:ℝ)*B := by linarith
  rw [ha] at e3 e2
  have hc : c=(4/3:ℝ)*C := by linarith
  rw [hb] at e2
  rw [hb,hc] at e1
  rw [hc] at e0
  have hd : d=(2/9:ℝ)*B^2 := by
    nlinarith only [e2]
  have hBC : B*C=0 := by
    have he : 6 * (4 / 3 * B) * C - 4 / 3 * C * B=(20/3:ℝ)*(B*C) := by ring
    rw [he] at e1
    linarith
  rcases mul_eq_zero.mp hBC with hB | hC
  · refine ⟨hB,?_⟩
    rw [hB] at e0
    have he : C^2=0 := by nlinarith only [e0]
    exact sq_eq_zero_iff.mp he
  · refine ⟨?_,hC⟩
    rw [hC,hd] at e0
    have he : B^3=0 := by nlinarith only [e0]
    exact pow_eq_zero he

#print axioms depressed_cubic_from_quartic_gradient
end WassersteinHermite
