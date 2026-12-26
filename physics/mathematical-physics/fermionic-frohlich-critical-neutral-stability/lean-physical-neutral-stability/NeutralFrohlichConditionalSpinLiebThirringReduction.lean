import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
The conditional kinetic Lieb–Thirring minimization in §5.1 of the
Fröhlich paper. This file proves the exact q*b^(5/2) dependence propagated
through the cap inequality. The actual one-center cutoff estimate,
Lieb–Thirring inequality for an antisymmetric conditional spinor, and
Voronoi cap L^(5/2) estimate are explicit analytical inputs here.
-/

noncomputable section
open MeasureTheory

namespace NeutralFrohlichLT

/-- A pointwise upper estimate for the magnitude of the exact minimum in
the nonnegative density variable. The sufficient constant one follows
from splitting at ρ^(2/3)=B/A; optimal scalar constants are not needed. -/
theorem lieb_thirring_pointwise_density_min_bound {A B ρ : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hρ : 0 ≤ ρ) :
    -(B ^ (5 / 2 : ℝ) / A ^ (3 / 2 : ℝ)) ≤
      A * ρ ^ (5 / 3 : ℝ) - B * ρ := by
  have hSplit : ρ ^ (5 / 3 : ℝ) = ρ ^ (2 / 3 : ℝ) * ρ := by
    rw [show (5 / 3 : ℝ) = (2 / 3 : ℝ) + 1 by norm_num,
      Real.rpow_add_of_nonneg hρ (by norm_num) zero_le_one, Real.rpow_one]
  have hExp : B * (B / A) ^ (3 / 2 : ℝ) =
      B ^ (5 / 2 : ℝ) / A ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow hB hA.le, ← mul_div_assoc]
    congr 1
    rw [show (5 / 2 : ℝ) = (1 : ℝ) + (3 / 2 : ℝ) by norm_num,
      Real.rpow_add_of_nonneg hB zero_le_one (by norm_num), Real.rpow_one]
  by_cases hSmall : ρ ^ (2 / 3 : ℝ) ≤ B / A
  · have hBack : (ρ ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ρ := by
      rw [← Real.rpow_mul hρ]
      norm_num
    have hρsmall : ρ ≤ (B / A) ^ (3 / 2 : ℝ) := by
      rw [← hBack]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hρ _) hSmall (by norm_num)
    rw [← hExp]
    calc
      _ ≤ -(B * ρ) := neg_le_neg (mul_le_mul_of_nonneg_left hρsmall hB)
      _ ≤ _ := by
        have hn : 0 ≤ A * ρ ^ (5 / 3 : ℝ) := mul_nonneg hA.le (Real.rpow_nonneg hρ _)
        linarith
  · have hLarge : B ≤ A * ρ ^ (2 / 3 : ℝ) := by
      have h := (div_le_iff₀ hA).1 (le_of_lt (lt_of_not_ge hSmall))
      simpa only [mul_comm] using h
    have hn : 0 ≤ A * ρ ^ (5 / 3 : ℝ) - B * ρ := by
      rw [hSplit, ← mul_assoc]
      exact sub_nonneg.2 (mul_le_mul_of_nonneg_right hLarge hρ)
    exact (neg_nonpos.mpr (div_nonneg (Real.rpow_nonneg hB _) (Real.rpow_nonneg hA.le _))).trans hn

def conditionalCapConstant (K C : ℝ) : ℝ := C ^ (5 / 2 : ℝ) / (K / 2) ^ (3 / 2 : ℝ)

/-- The true spin counting factor q after optimizing the q^(-2/3) coefficient.
The product of fractional powers is evaluated, not imposed as a black box. -/
theorem spin_lieb_thirring_pointwise {K q C b W ρ : ℝ}
    (hK : 0 < K) (hq : 0 < q) (hC : 0 ≤ C) (hb : 0 ≤ b) (hW : 0 ≤ W) (hρ : 0 ≤ ρ) :
    -(conditionalCapConstant K C * q * b ^ (5 / 2 : ℝ) * W ^ (5 / 2 : ℝ)) ≤
      (K / (2 * q ^ (2 / 3 : ℝ))) * ρ ^ (5 / 3 : ℝ) - (C * b * W) * ρ := by
  let A : ℝ := K / (2 * q ^ (2 / 3 : ℝ))
  have hA : 0 < A := div_pos hK (mul_pos zero_lt_two (Real.rpow_pos_of_pos hq _))
  have hDen : 0 < (K / 2) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos hK zero_lt_two) _
  have hAPow : A ^ (3 / 2 : ℝ) = (K / 2) ^ (3 / 2 : ℝ) / q := by
    have hAeq : A = (K / 2) / (q ^ (2 / 3 : ℝ)) := by
      dsimp only [A]
      field_simp [(Real.rpow_pos_of_pos hq (2 / 3 : ℝ)).ne'] <;> ring
    rw [hAeq, Real.div_rpow (by positivity) (Real.rpow_nonneg hq.le _) , ← Real.rpow_mul hq.le]
    norm_num
  have hBpow :
      (C * b * W) ^ (5 / 2 : ℝ) / A ^ (3 / 2 : ℝ) =
        conditionalCapConstant K C * q * b ^ (5 / 2 : ℝ) * W ^ (5 / 2 : ℝ) := by
    rw [hAPow, Real.mul_rpow (mul_nonneg hC hb) hW, Real.mul_rpow hC hb]
    unfold conditionalCapConstant
    field_simp [hDen.ne', hq.ne'] <;> ring
  rw [← hBpow]
  exact lieb_thirring_pointwise_density_min_bound hA (mul_nonneg (mul_nonneg hC hb) hW) hρ

/-- One conditional spinor fiber in §5.1. The cutoff estimate and
spin-sensitive kinetic Lieb–Thirring estimate combine with the exact
cap integral to give the specific b^(5/2) anchor error used in averaging. -/
theorem conditional_probe_bound_from_spin_lt_and_voronoi_cap
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ρ W : Ω → ℝ)
    (K q C Ccap b T near anchor : ℝ)
    (hK : 0 < K) (hq : 0 < q) (hC : 0 ≤ C) (hCcap : 0 ≤ Ccap) (hb : 0 ≤ b)
    (hρ : ∀ x, 0 ≤ ρ x) (hW : ∀ x, 0 ≤ W x)
    (hIρ : Integrable (fun x => ρ x ^ (5 / 3 : ℝ)) μ)
    (hIW : Integrable (fun x => W x ^ (5 / 2 : ℝ)) μ)
    (hIMix : Integrable (fun x => W x * ρ x) μ)
    (hHardyCutoff : (1 / 2 : ℝ) * T - C * b * (∫ x, W x * ρ x ∂μ) ≤ T - b * near)
    (hLT : (K / (q ^ (2 / 3 : ℝ))) * (∫ x, ρ x ^ (5 / 3 : ℝ) ∂μ) ≤ T)
    (hCap : (∫ x, W x ^ (5 / 2 : ℝ) ∂μ) ≤ Ccap * anchor) :
    b * near - (conditionalCapConstant K C * Ccap) * q * b ^ (5 / 2 : ℝ) * anchor ≤ T := by
  let A : ℝ := K / (2 * q ^ (2 / 3 : ℝ))
  let E : ℝ := conditionalCapConstant K C * q * b ^ (5 / 2 : ℝ)
  have hE : 0 ≤ E := by
    unfold E conditionalCapConstant
    exact mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hC _)
      (Real.rpow_nonneg (by positivity) _)) hq.le) (Real.rpow_nonneg hb _)
  have hPt (x : Ω) :
      (-E) * W x ^ (5 / 2 : ℝ) ≤ A * ρ x ^ (5 / 3 : ℝ) - (C * b) * (W x * ρ x) := by
    have h := spin_lieb_thirring_pointwise hK hq hC hb (hW x) (hρ x)
    change -(E * W x ^ (5 / 2 : ℝ)) ≤ A * ρ x ^ (5 / 3 : ℝ) - (C * b * W x) * ρ x at h
    simpa only [neg_mul, mul_assoc] using h
  have hRaw := integral_mono (hIW.const_mul (-E))
    ((hIρ.const_mul A).sub (hIMix.const_mul (C * b))) hPt
  change (∫ x, (-E) * W x ^ (5 / 2 : ℝ) ∂μ) ≤
    (∫ x, A * ρ x ^ (5 / 3 : ℝ) - (C * b) * (W x * ρ x) ∂μ) at hRaw
  rw [integral_sub (hIρ.const_mul A) (hIMix.const_mul (C * b)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hRaw
  have hHalf : A * (∫ x, ρ x ^ (5 / 3 : ℝ) ∂μ) ≤ (1 / 2 : ℝ) * T := by
    calc
      _ = (1 / 2 : ℝ) * ((K / q ^ (2 / 3 : ℝ)) * (∫ x, ρ x ^ (5 / 3 : ℝ) ∂μ)) := by
        dsimp only [A]
        field_simp [(Real.rpow_pos_of_pos hq (2 / 3 : ℝ)).ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLT (by norm_num)
  have hNegCap := mul_le_mul_of_nonpos_left hCap (neg_nonpos.mpr hE)
  calc
    _ = b * near + (-E) * (Ccap * anchor) := by dsimp only [E]; ring
    _ ≤ b * near + (-E) * (∫ x, W x ^ (5 / 2 : ℝ) ∂μ) := add_le_add_left hNegCap _
    _ ≤ b * near + (A * (∫ x, ρ x ^ (5 / 3 : ℝ) ∂μ) - C * b * (∫ x, W x * ρ x ∂μ)) :=
      add_le_add_left hRaw _
    _ ≤ T := by linarith [hHardyCutoff, hHalf]

end NeutralFrohlichLT

#print axioms NeutralFrohlichLT.spin_lieb_thirring_pointwise
#print axioms NeutralFrohlichLT.conditional_probe_bound_from_spin_lt_and_voronoi_cap
