import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace BaranCone
noncomputable section
/-
Adapted helper block only (csin, ccos, rsin, rcos).
Source: Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean
Mathlib commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7,
source blob eab8435a7894f87478844d19bdb7055808162583.

Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne, Benjamin Davidson

Modifications: the helpers are extracted and renamed, use qualified Complex and
Real names, and expose only the derivatives needed by this certificate. The
upstream license is reproduced in LICENSE-APACHE.
-/
theorem csin (x : ℂ) : HasStrictDerivAt Complex.sin (Complex.cos x) x := by
  open Complex in
  simp only [Complex.cos, div_eq_mul_inv]
  open Complex in
  convert ((((hasStrictDerivAt_id x).fun_neg.mul_const I).cexp.sub
    ((hasStrictDerivAt_id x).mul_const I).cexp).mul_const I).mul_const (2 : ℂ)⁻¹ using 1
  open Complex in
  simp only [id]
  open Complex in
  rw [sub_mul, mul_assoc, mul_assoc, I_mul_I, neg_one_mul, neg_neg, mul_one, one_mul, mul_assoc,
    I_mul_I, mul_neg_one, sub_neg_eq_add, add_comm]

theorem ccos (x : ℂ) : HasStrictDerivAt Complex.cos (-Complex.sin x) x := by
  open Complex in
  simp only [Complex.sin, div_eq_mul_inv, neg_mul_eq_neg_mul]
  open Complex in
  convert (((hasStrictDerivAt_id x).mul_const I).cexp.add
    ((hasStrictDerivAt_id x).fun_neg.mul_const I).cexp).mul_const (2 : ℂ)⁻¹ using 1
  simp only [id]
  ring

theorem rsin (x : ℝ) : HasDerivAt Real.sin (Real.cos x) x :=
  (csin x).real_of_complex.hasDerivAt
theorem rcos (x : ℝ) : HasDerivAt Real.cos (-Real.sin x) x :=
  (ccos x).real_of_complex.hasDerivAt

-- End of adapted Mathlib helper block. The cone proof begins below.
def h (t : ℝ) := Real.sin (t/2)
def p (t : ℝ) := h t ^ 2
def cp (t : ℝ) := Real.cos (t/2)
theorem h_deriv (t : ℝ) : HasDerivAt h (cp t/2) t := by
  have hhalf : HasDerivAt (fun s : ℝ => s/2) (1/2) t :=
    (hasDerivAt_id t).div_const 2
  simpa [h,cp,div_eq_mul_inv] using (rsin (t/2)).comp t hhalf
theorem p_deriv (t : ℝ) : HasDerivAt p (h t*cp t) t := by
  unfold p
  convert (h_deriv t).pow 2 using 1 <;> ring
theorem cp_deriv (t : ℝ) : HasDerivAt cp (-h t/2) t := by
  have hhalf : HasDerivAt (fun s : ℝ => s/2) (1/2) t :=
    (hasDerivAt_id t).div_const 2
  simpa [h,cp,div_eq_mul_inv] using (rcos (t/2)).comp t hhalf
theorem p_second (t : ℝ) :
    HasDerivAt (deriv p) ((cp t ^ 2-h t ^ 2)/2) t := by
  have hp : deriv p = fun s => h s*cp s := funext fun s => (p_deriv s).deriv
  rw [hp]
  convert (h_deriv t).mul (cp_deriv t) using 1
  ring

theorem warped_derivative_identity (k t : ℝ) (ht : 0<t) (ht' : t<Real.pi) :
    deriv (deriv p) t+k*(deriv h t/h t)*deriv p t-k =
      (1-k)/2-(1+k/2)*p t := by
  have hh : h t ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [Real.pi_pos]))
  have hc : cp t ^ 2 + h t ^ 2 = 1 := by
    simpa [h,cp,add_comm] using Real.sin_sq_add_cos_sq (t/2)
  rw [(p_second t).deriv,(h_deriv t).deriv,(p_deriv t).deriv]
  have hterm : k*(cp t/2/h t)*(h t*cp t) = k*(cp t^2)/2 := by
    field_simp
  rw [hterm]
  unfold p
  nlinarith only [hc,congrArg (fun x : ℝ => k*x) hc]

def value (k P z : ℝ) := (1-k)/2 * (z/P) - (1+k/2)*z
def cone {k : ℕ} (P : ℝ) (z : Fin k → ℝ) : Prop :=
  0<P ∧ P<1 ∧ (∑ i, (z i)^2)<P^2
def axial {k : ℕ} (j : Fin k) (ζ : ℝ) (i : Fin k) := if i=j then ζ else 0
def affine {k : ℕ} (A B : ℝ) (D : Fin k → ℝ) (P : ℝ) (z : Fin k → ℝ) :=
  A+B*P+∑ i, D i*z i

theorem axial_norm_sq {k : ℕ} (j : Fin k) (ζ : ℝ) :
    (∑ i, (axial j ζ i)^2) = ζ^2 := by
  simp [axial, ite_pow, Finset.sum_ite_eq']

theorem affine_axial {k : ℕ} (j : Fin k) (A B ζ P : ℝ) (D : Fin k → ℝ) :
    affine A B D P (axial j ζ) = A+B*P+D j*ζ := by
  simp [affine,axial,mul_ite,Finset.sum_ite_eq']

theorem four_points_no_affine (k : ℕ) (hk : 2≤k) (j : Fin k) :
    ¬ ∃ A B : ℝ, ∃ D : Fin k → ℝ,
      ∀ P z, cone P z → value (k:ℝ) P (z j) = affine A B D P z := by
  rintro ⟨A,B,D,H⟩
  have eval (P ζ : ℝ) (hP : 0<P) (hP' : P<1) (hζ : ζ^2<P^2) :
      value (k:ℝ) P ζ=A+B*P+D j*ζ := by
    have H' := H P (axial j ζ) ⟨hP,hP',by rwa [axial_norm_sq]⟩
    rw [affine_axial] at H'
    simpa [axial] using H'
  have h1 := eval (1/3) (1/6) (by norm_num) (by norm_num) (by norm_num)
  have h2 := eval (1/3) (-1/6) (by norm_num) (by norm_num) (by norm_num)
  have h3 := eval (2/3) (1/6) (by norm_num) (by norm_num) (by norm_num)
  have h4 := eval (2/3) (-1/6) (by norm_num) (by norm_num) (by norm_num)
  have hk' : (2:ℝ)≤k := by exact_mod_cast hk
  norm_num [value] at h1 h2 h3 h4
  linarith only [h1,h2,h3,h4,hk']
theorem warped_coordinate_formula (k t y : ℝ) (ht : 0<t) (ht' : t<Real.pi) :
    (deriv (deriv p) t+k*(deriv h t/h t)*deriv p t-k)*y =
      value k (p t) (p t*y) := by
  rw [warped_derivative_identity k t ht ht']
  have hh : h t ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [Real.pi_pos]))
  have hp : p t ≠ 0 := pow_ne_zero 2 hh
  unfold value
  field_simp
#print axioms warped_coordinate_formula
#print axioms warped_derivative_identity
#print axioms four_points_no_affine
end
end BaranCone
