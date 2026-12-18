import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace IsotropicSteering
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def pairGram (u v : E) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ⟪(![u,v] : Fin 2 → E) i, (![u,v] : Fin 2 → E) j⟫_ℂ

theorem pairGram_det (u v : E) :
    (pairGram u v).det = ((‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖⟪u,v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [pairGram, Matrix.cons_val_zero, Matrix.cons_val_one,
    inner_self_eq_norm_sq_to_K]
  rw [← inner_conj_symm v u, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

theorem pairGram_det_sub_smul (u v : E) (a : ℂ) :
    (pairGram u (v - a • u)).det = (pairGram u v).det := by
  simp only [Matrix.det_fin_two, pairGram, Matrix.cons_val_zero, Matrix.cons_val_one,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
  ring

theorem projected_pair_penalty (Q : E →ₗ[ℂ] F) (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖)
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ((pairGram (Q u) (Q v)).det).re ≤ 1 - ‖⟪u,v⟫_ℂ‖ ^ 2 := by
  let a := ⟪u,v⟫_ℂ
  let w := v - a • u
  have horth : ⟪u,w⟫_ℂ = 0 := by
    simp [w, a, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
  have hid : ‖w‖ ^ 2 = 1 - ‖a‖ ^ 2 := by
    have hh := congrArg Complex.re (pairGram_det_sub_smul u v a)
    change ((pairGram u w).det).re = ((pairGram u v).det).re at hh
    rw [pairGram_det, pairGram_det] at hh
    simpa only [Complex.ofReal_re, hu, hv, horth, norm_zero, zero_pow (by decide : 2 ≠ 0), one_pow, one_mul, sub_zero, a] using hh
  have hmul : ‖Q u‖ ^ 2 * ‖Q w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have ha : ‖Q u‖ ^ 2 ≤ 1 := by
      have hh := hQ u
      rw [hu] at hh
      nlinarith [norm_nonneg (Q u)]
    have hb : ‖Q w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hQ w) _
    calc
      _ ≤ 1 * ‖Q w‖ ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
      _ ≤ _ := by simpa using hb
  have hrewrite : (pairGram (Q u) (Q w)).det = (pairGram (Q u) (Q v)).det := by
    simpa only [w, map_sub, map_smul] using pairGram_det_sub_smul (Q u) (Q v) a
  rw [← hrewrite, pairGram_det, Complex.ofReal_re, ← hid]
  linarith [sq_nonneg ‖⟪Q u,Q w⟫_ℂ‖]

#print axioms pairGram_det
#print axioms pairGram_det_sub_smul
#print axioms projected_pair_penalty
end IsotropicSteering
