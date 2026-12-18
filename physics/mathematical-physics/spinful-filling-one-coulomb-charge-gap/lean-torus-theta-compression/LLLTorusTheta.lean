import LLLVacuumFormFactor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory
namespace LLLCharge
noncomputable section

def thetaSummand (a L : ℝ) (l n : ℤ) (x y : ℝ) : ℂ :=
  (oscillator 0 (x-((l:ℝ)*a+(n:ℝ)*L)):ℂ) *
    Complex.exp (-Complex.I * (((l:ℝ)*a+(n:ℝ)*L):ℂ) * (y:ℂ))

def torusTheta (a L : ℝ) (l : ℤ) (x y : ℝ) : ℂ :=
  (Real.sqrt L:ℂ)⁻¹ * ∑' n : ℤ, thetaSummand a L l n x y

theorem torusTheta_twist_x (a L : ℝ) (l : ℤ) (x y : ℝ) :
    torusTheta a L l (x+L) y =
      Complex.exp (-Complex.I*(L:ℂ)*(y:ℂ)) * torusTheta a L l x y := by
  unfold torusTheta
  rw [mul_left_comm]
  congr 1
  rw [← tsum_mul_left]
  have E := (Equiv.addRight (-1:ℤ)).tsum_eq
    (fun n : ℤ => Complex.exp (-Complex.I*(L:ℂ)*(y:ℂ))*thetaSummand a L l n x y)
  rw [← E]
  apply tsum_congr
  intro n
  change thetaSummand a L l n (x+L) y =
    Complex.exp (-Complex.I*(L:ℂ)*(y:ℂ))*thetaSummand a L l (n+ -1) x y
  unfold thetaSummand
  have A : x+L-((l:ℝ)*a+(n:ℝ)*L) = x-((l:ℝ)*a+((n+ -1:ℤ):ℝ)*L) := by
    push_cast
    ring
  rw [A]
  push_cast
  rw [mul_left_comm,← Complex.exp_add]
  congr 2
  ring

theorem torus_character_integral {a L : ℝ} (ha : 0<a) (hdual : a*L=2*Real.pi) (n : ℤ) :
    (∫ y in (0:ℝ)..L, Complex.exp (Complex.I*(n:ℂ)*(a:ℂ)*(y:ℂ))) =
    if n=0 then (L:ℂ) else 0 := by
  by_cases h : n=0
  · subst n
    simp [intervalIntegral.integral_const]
  · rw [if_neg h]
    let c : ℂ := Complex.I*(n:ℂ)*(a:ℂ)
    have hc : c≠0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h))
      (by exact_mod_cast ha.ne')
    change (∫ y in (0:ℝ)..L, Complex.exp (c*(y:ℂ)))=_
    rw [integral_exp_mul_complex hc]
    have H : (a:ℂ)*(L:ℂ)=2*(Real.pi:ℂ) := by exact_mod_cast hdual
    have E : c*(L:ℂ) = (n:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
      dsimp [c]
      rw [mul_assoc, mul_assoc, H]
      ring
    rw [E,Complex.exp_int_mul_two_pi_mul_I]
    simp

theorem torusTheta_period_y {M : ℕ} (a L : ℝ) (l : ℤ) (x y : ℝ)
    (hdual : a*L=2*Real.pi) (hgrid : (M:ℝ)*a=L) :
    torusTheta a L l x (y+L)=torusTheta a L l x y := by
  unfold torusTheta
  congr 1
  apply tsum_congr
  intro n
  unfold thetaSummand
  have Hd : (a:ℂ)*(L:ℂ)=2*(Real.pi:ℂ) := by exact_mod_cast hdual
  have Hg : (M:ℂ)*(a:ℂ)=L := by exact_mod_cast hgrid
  have H : -Complex.I*(((l:ℝ)*a+(n:ℝ)*L):ℂ)*((y+L:ℝ):ℂ) =
      -Complex.I*(((l:ℝ)*a+(n:ℝ)*L):ℂ)*(y:ℂ) +
      ((-(l+n*(M:ℤ)):ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
    push_cast
    rw [← Hg]
    have E : (a:ℂ) * ((M:ℂ)*(a:ℂ)) = 2*(Real.pi:ℂ) := by rw [Hg,Hd]
    linear_combination (-Complex.I*((l:ℂ)+(n:ℂ)*(M:ℂ))) * E
  rw [H,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

#print axioms torusTheta_twist_x
#print axioms torusTheta_period_y
#print axioms torus_character_integral
end
end LLLCharge
