import MakCountableSchur
import MakTraceLimit

open Finset
open scoped ENNReal
namespace MakWindow

abbrev L2 (V : Type*) := lp (fun _ : V => ℝ) (2 : ℝ≥0∞)

structure LocalStep (V : Type*) where
  w : V → V → ℝ
  row : V → Finset V
  q : ℝ
  q_nonneg : 0 ≤ q
  nonneg : ∀ i j, 0 ≤ w i j
  support : ∀ i j, j ∉ row i → w i j = 0
  rowSum : ∀ i, ∑ j ∈ row i, w i j ≤ q
  colSum : ∀ j (s : Finset V), ∑ i ∈ s, w i j ≤ q

variable {V : Type*}

noncomputable def LocalStep.eval (W : LocalStep V) (f : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ W.row i, W.w i j * f j

theorem l2_squares (u : L2 V) : Summable (fun i => (u i)^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    (lp.memℓp u).summable (by norm_num)

theorem l2_norm_sq (u : L2 V) : ‖u‖^2 = ∑' i, (u i)^2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num) u

noncomputable def LocalStep.image (W : LocalStep V) (f : L2 V) : L2 V :=
  ⟨W.eval f, by
    apply memℓp_gen
    simpa only [LocalStep.eval, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      (local_schur_sq W.w W.row W.q W.q_nonneg W.nonneg W.support W.rowSum W.colSum
        f (l2_squares f)).1⟩

theorem LocalStep.image_norm (W : LocalStep V) (f : L2 V) :
    ‖W.image f‖ ≤ W.q * ‖f‖ := by
  have h := (local_schur_sq W.w W.row W.q W.q_nonneg W.nonneg W.support W.rowSum W.colSum
    f (l2_squares f)).2
  change ∑' i, (W.image f i)^2 ≤ W.q^2 * ∑' i, (f i)^2 at h
  rw [← l2_norm_sq, ← l2_norm_sq, ← mul_pow] at h
  exact le_of_sq_le_sq h (mul_nonneg W.q_nonneg (norm_nonneg _))

noncomputable def LocalStep.operator (W : LocalStep V) : L2 V →L[ℝ] L2 V :=
  (show L2 V →ₗ[ℝ] L2 V from {
    toFun := W.image
    map_add' := by
      intro a b
      ext i
      change (∑ j ∈ W.row i, W.w i j * (a j+b j)) =
        (∑ j ∈ W.row i, W.w i j * a j) + ∑ j ∈ W.row i, W.w i j * b j
      simp_rw [mul_add, sum_add_distrib]
    map_smul' := by
      intro c a
      ext i
      change (∑ j ∈ W.row i, W.w i j * (c*a j)) = c * (∑ j ∈ W.row i, W.w i j * a j)
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring }).mkContinuous W.q W.image_norm

theorem LocalStep.operator_norm (W : LocalStep V) : ‖W.operator‖ ≤ W.q :=
  ContinuousLinearMap.opNorm_le_bound _ W.q_nonneg W.image_norm
end MakWindow
