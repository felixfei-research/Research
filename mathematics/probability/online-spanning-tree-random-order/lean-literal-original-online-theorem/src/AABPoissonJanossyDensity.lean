import AABPoissonArrivalRegeneration
import AABPoissonCompletionRace
import Mathlib.LinearAlgebra.Matrix.Block
open MeasureTheory ProbabilityTheory Set Matrix Finset
open scoped ENNReal BigOperators Matrix
noncomputable section
namespace AABFluid
open Classical

def arrivalCumulative {k : ℕ} (x : Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ j : Fin k, if j ≤ i then x j else 0

def arrivalCumulativeMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => if j ≤ i then 1 else 0

theorem arrivalCumulative_matrix_det (k : ℕ) :
    (arrivalCumulativeMatrix k).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [arrivalCumulativeMatrix]
  · intro i j h
    exact if_neg (not_le_of_gt (show i < j from h))

theorem arrivalCumulative_matrix (k : ℕ) :
    ⇑(Matrix.toLin' (arrivalCumulativeMatrix k)) = arrivalCumulative := by
  funext x i
  rw [Matrix.toLin'_apply]
  simp only [Matrix.mulVec, dotProduct, arrivalCumulative,arrivalCumulativeMatrix]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all

theorem arrivalCumulative_lebesgue_preserving (k : ℕ) :
    MeasurePreserving (arrivalCumulative (k:=k)) volume volume := by
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi
    (M:=arrivalCumulativeMatrix k) (by simp [arrivalCumulative_matrix_det])
  rw [arrivalCumulative_matrix, arrivalCumulative_matrix_det] at h
  refine ⟨?_, by simpa using h⟩
  rw [← arrivalCumulative_matrix]
  exact (Matrix.toLin' (arrivalCumulativeMatrix k)).continuous_of_finiteDimensional.measurable

theorem arrivalCumulative_last {k : ℕ} (x : Fin (k+1) → ℝ) :
    arrivalCumulative x (Fin.last k) = ∑ i,x i := by
  unfold arrivalCumulative
  simp [Fin.le_last]

/-- Product of the exact interarrival densities, including no further arrival
through the horizon, on the positive-increment simplex. -/
theorem arrival_gaps_censored_janossy_density {k : ℕ} (x : Fin (k+1) → ℝ)
    (hx : ∀ i, 0 < x i) {r T : ℝ} (hr : 0<r)
    (hT : arrivalCumulative x (Fin.last k) ≤ T) :
    (∏ i,exponentialPDF r (x i)) *
      expMeasure r (Ioi (T-arrivalCumulative x (Fin.last k))) =
      ENNReal.ofReal (r^(k+1)*Real.exp (-(r*T))) := by
  rw [expMeasure_survival hr, if_pos (sub_nonneg.mpr hT)]
  simp_rw [exponentialPDF_of_nonneg (le_of_lt (hx _))]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
  rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => by positivity)]
  congr 1
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_sum,
    mul_assoc, ← Real.exp_add]
  rw [arrivalCumulative_last]
  congr 2
  rw [show (∑ i : Fin (k+1), -(r*x i)) = -r*(∑ i,x i) by
    simpa only [neg_mul] using (Finset.mul_sum Finset.univ x (-r)).symm]
  ring

#print axioms arrivalCumulative_lebesgue_preserving
#print axioms arrival_gaps_censored_janossy_density
end AABFluid
