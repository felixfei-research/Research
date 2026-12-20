import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Real sine/cosine Lipschitzness in the existing pinned cache

The strict exponential derivative calculations are the corresponding
two local calculations from Mathlib's Trigonometric/Deriv at f897ebcf,
adapted under separate names so this small isolated backend need not
rebuild that full import graph. This is a routine provider, not a
novel result or reservoir coverage.
-/

namespace FermionicReservoir

open Complex

private theorem complexSineDerivative (x : ℂ) : HasStrictDerivAt Complex.sin (Complex.cos x) x := by
  simp only [cos, div_eq_mul_inv]
  convert ((((hasStrictDerivAt_id x).fun_neg.mul_const I).cexp.sub
    ((hasStrictDerivAt_id x).mul_const I).cexp).mul_const I).mul_const (2 : ℂ)⁻¹ using 1
  simp only [id]
  rw [sub_mul, mul_assoc, mul_assoc, I_mul_I, neg_one_mul, neg_neg, mul_one, one_mul, mul_assoc,
    I_mul_I, mul_neg_one, sub_neg_eq_add, add_comm]

private theorem complexCosineDerivative (x : ℂ) : HasStrictDerivAt Complex.cos (-Complex.sin x) x := by
  simp only [sin, div_eq_mul_inv, neg_mul_eq_neg_mul]
  convert (((hasStrictDerivAt_id x).mul_const I).cexp.add
    ((hasStrictDerivAt_id x).fun_neg.mul_const I).cexp).mul_const (2 : ℂ)⁻¹ using 1
  simp only [id]
  ring

private theorem realSineDerivative (x : ℝ) : HasDerivAt Real.sin (Real.cos x) x :=
  ((complexSineDerivative x).real_of_complex : HasStrictDerivAt Real.sin (Real.cos x) x).hasDerivAt

private theorem realCosineDerivative (x : ℝ) : HasDerivAt Real.cos (-Real.sin x) x :=
  ((complexCosineDerivative x).real_of_complex : HasStrictDerivAt Real.cos (-Real.sin x) x).hasDerivAt

theorem realSin_abs_sub_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x-y| := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (C := (1 : ℝ)) (fun t _ => (realSineDerivative t).differentiableAt)
    (fun t _ => by rw [(realSineDerivative t).deriv, Real.norm_eq_abs]; exact Real.abs_cos_le_one t)
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using h

theorem realCos_abs_sub_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x-y| := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (C := (1 : ℝ)) (fun t _ => (realCosineDerivative t).differentiableAt)
      (fun t _ => by
        rw [(realCosineDerivative t).deriv, Real.norm_eq_abs, abs_neg]
        exact Real.abs_sin_le_one t)
      (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using h

end FermionicReservoir
