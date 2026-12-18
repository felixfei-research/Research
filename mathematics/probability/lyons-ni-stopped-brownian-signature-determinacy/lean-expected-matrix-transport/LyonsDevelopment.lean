import LyonsWord
import Mathlib.Analysis.Matrix
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace Matrix.Norms.Operator
noncomputable section
namespace LyonsTransport

abbrev Mat (k : ℕ) := Matrix (Fin (k+1)) (Fin (k+1)) ℂ

def wordMatrix {d k : ℕ} (B : Fin d → Mat k) (w : List (Fin d)) : Mat k :=
  (w.map B).prod

def entireWords {d : ℕ} (q : List (Fin d) → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → Summable fun n =>
    (∑ w : Fin n → Fin d, ‖q (List.ofFn w)‖) * R^n

def matrixCoeff {d k : ℕ} (B : Fin d → Mat k) (a b : Fin (k+1))
    (q : List (Fin d) → ℝ) (n : ℕ) : ℂ :=
  ∑ w : Fin n → Fin d, wordMatrix B (List.ofFn w) a b * (q (List.ofFn w) : ℂ)

def matrixDev {d k : ℕ} (B : Fin d → Mat k) (a b : Fin (k+1))
    (q : List (Fin d) → ℝ) (z : ℂ) : ℂ :=
  ∑' n, matrixCoeff B a b q n * z^n

theorem norm_wordMatrix {d k : ℕ} (B : Fin d → Mat k) (C : ℝ)
    (hC : ∀ i, ‖B i‖ ≤ C) (w : List (Fin d)) :
    ‖wordMatrix B w‖ ≤ C^w.length := by
  induction w with
  | nil => simp [wordMatrix]
  | cons a w ih =>
    simp only [wordMatrix,List.map_cons,List.prod_cons,List.length_cons,pow_succ] at *
    exact (norm_mul_le _ _).trans (by
      rw [mul_comm (C^w.length) C]
      exact mul_le_mul (hC a) ih (norm_nonneg _) ((norm_nonneg _).trans (hC a)))

theorem norm_entry_word {k : ℕ} (M : Mat k) (a b : Fin (k+1)) :
    ‖M a b‖ ≤ ‖M‖ := by
  change ‖M a b‖₊ ≤ ‖M‖₊
  rw [Matrix.linfty_opNNNorm_def]
  exact (Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ b)).trans
    (Finset.le_sup (f:=fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ a))

theorem matrix_coeff_summable {d k : ℕ} (B : Fin d → Mat k) (a b : Fin (k+1))
    (q : List (Fin d) → ℝ) (hq : entireWords q) (r : ℝ≥0) :
    Summable fun n => ‖matrixCoeff B a b q n‖ * (r:ℝ)^n := by
  let C : ℝ := ↑(Finset.univ.sup fun i : Fin d => ‖B i‖₊)
  have hC (i : Fin d) : ‖B i‖ ≤ C :=
    (Finset.le_sup (f:=fun i => ‖B i‖₊) (Finset.mem_univ i) : ‖B i‖₊ ≤ _)
  have h0 : 0 ≤ C := NNReal.zero_le_coe
  refine (hq (C*r) (mul_nonneg h0 r.coe_nonneg)).of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)) ?_
  intro n
  rw [mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg r.coe_nonneg _)
  unfold matrixCoeff
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => by
    rw [norm_mul, Complex.norm_real, mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((norm_entry_word _ _ _).trans (by simpa using norm_wordMatrix B C hC (List.ofFn w)))
      (norm_nonneg _))

theorem entire_matrixDev {d k : ℕ} (B : Fin d → Mat k) (a b : Fin (k+1))
    (q : List (Fin d) → ℝ) (hq : entireWords q) (z : ℂ) :
    AnalyticAt ℂ (matrixDev B a b q) z := by
  let P := FormalMultilinearSeries.ofScalars ℂ (matrixCoeff B a b q)
  have ht : P.radius = ⊤ := FormalMultilinearSeries.radius_eq_top_of_summable_norm P
    (fun r => by simpa [P,FormalMultilinearSeries.ofScalars_norm] using
      matrix_coeff_summable B a b q hq r)
  have hP : P.sum = matrixDev B a b q := FormalMultilinearSeries.ofScalarsSum_eq_tsum _
  rw [← hP]
  apply (P.hasFPowerSeriesOnBall (by simp [ht])).analyticOnNhd
  simp [ht,edist_ne_top]

#print axioms entire_matrixDev
