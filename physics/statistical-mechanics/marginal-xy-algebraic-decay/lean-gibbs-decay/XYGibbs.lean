import XYFubini
import Mathlib.Analysis.Calculus.ParametricIntegral
open Set MeasureTheory Complex
open scoped Real
noncomputable section
namespace MarginalXY

def budget {n : ℕ} (K : Fin n → Fin n → ℝ) : ℝ :=
  ∑ p ∈ bonds n, |K p.1 p.2|

lemma energy_abs_le {n : ℕ} (K : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) :
    |realEnergy K θ| ≤ budget K := by
  unfold realEnergy budget
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

def realPartition {n : ℕ} (K : Fin n → Fin n → ℝ) : ℝ :=
  ∫ θ : Fin n → ℝ, Real.exp (realEnergy K θ) ∂angleProduct n

lemma gibbs_integrable {n : ℕ} (K : Fin n → Fin n → ℝ) :
    Integrable (fun θ => Real.exp (realEnergy K θ)) (angleProduct n) := by
  apply continuous_integrable_angle
  unfold realEnergy
  fun_prop

lemma angleProduct_pos (n : ℕ) : 0 < angleProduct n univ := by
  unfold angleProduct angleMeasure
  rw [Measure.pi_univ]
  have h : 0 < (volume.restrict (Ioc (0:ℝ) (2*Real.pi))) univ := by
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => h.ne')

theorem realPartition_pos {n : ℕ} (K : Fin n → Fin n → ℝ) : 0 < realPartition K := by
  have h : 0 < (angleProduct n).real univ :=
    ENNReal.toReal_pos (angleProduct_pos n).ne' (measure_ne_top _ _)
  have hnon : ∀ θ, Real.exp (-budget K) ≤ Real.exp (realEnergy K θ) := fun θ =>
    Real.exp_le_exp.mpr (by linarith [energy_abs_le K θ,neg_le_abs (realEnergy K θ)])
  unfold realPartition
  calc
    0 < (angleProduct n).real univ * Real.exp (-budget K) := mul_pos h (Real.exp_pos _)
    _ = ∫ _θ : Fin n → ℝ, Real.exp (-budget K) ∂angleProduct n := by simp
    _ ≤ _ := integral_mono (integrable_const _) (gibbs_integrable K) hnon

lemma partition_eq_real {n : ℕ} (K : Fin n → Fin n → ℝ) :
    partition K = (realPartition K : ℂ) := by
  unfold partition realPartition
  have he (θ : Fin n → ℝ) :
      boltzmann K (fun i => (θ i:ℂ)) = (Real.exp (realEnergy K θ):ℂ) := by
    unfold boltzmann energy realEnergy
    push_cast
    rfl
  simp_rw [he]
  exact integral_ofReal

theorem normalized_complex_rotation {n : ℕ} (K : Fin (n+1) → Fin (n+1) → ℝ)
    (x y : Fin (n+1)) (a : Fin (n+1) → ℝ) :
    ‖correlation K x y‖ ≤ Real.exp (-(a x-a y)) * (realPartition (boosted K a)/realPartition K) := by
  unfold correlation
  rw [all_coordinate_shift K x y a, norm_div, partition_eq_real, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (realPartition_pos K), ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (realPartition_pos K).le
  calc
    _ ≤ ∫ θ, ‖shiftedNumerator K x y a θ‖ ∂angleProduct (n+1) := norm_integral_le_integral_norm _
    _ = _ := by
      simp_rw [shiftedNumerator, actual_shift_norm]
      rw [integral_const_mul]
      rfl

#print axioms normalized_complex_rotation
end MarginalXY
