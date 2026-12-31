import GarriguePotentialProductSlice

noncomputable section
open scoped ENNReal NNReal BigOperators
open MeasureTheory Measure Set
namespace GarrigueFull
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "E" => (Fin d→ℝ)

theorem cartesian_basis_expand (x:E) : x = ∑ j : Fin d, (x j) • (Pi.single j (1:ℝ):E) := by
  ext i
  simp [Pi.single_apply]

theorem cartesian_opnorm_le_sum (A:E→L[ℝ] H) :
    ‖A‖ ≤ ∑ j : Fin d, ‖A (Pi.single j (1:ℝ))‖ := by
  apply A.opNorm_le_bound (by positivity)
  intro x
  nth_rw 1 [cartesian_basis_expand x]
  rw [_root_.map_sum]
  simp_rw [map_smul]
  calc
    _ ≤ ∑ j:Fin d, ‖(x j) • A (Pi.single j (1:ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ j:Fin d, ‖x‖ * ‖A (Pi.single j (1:ℝ))‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm x j) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

theorem cartesian_opnorm_sq_le_sum_sq (A:E→L[ℝ] H) :
    ‖A‖^2 ≤ (d:ℝ)^2 * ∑ j:Fin d, ‖A (Pi.single j (1:ℝ))‖^2 := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (cartesian_opnorm_le_sum A) |>.trans ?_
  let S := ∑ j:Fin d, ‖A (Pi.single j (1:ℝ))‖^2
  have hS : 0≤S := by dsimp [S]; positivity
  have hs : ∑ j:Fin d, ‖A (Pi.single j (1:ℝ))‖ ≤ (d:ℝ)*Real.sqrt S := by
    calc
      _ ≤ ∑ j:Fin d, Real.sqrt S := by
        apply Finset.sum_le_sum
        intro j _
        apply (Real.le_sqrt (norm_nonneg _) hS).mpr
        exact Finset.single_le_sum (f:=fun j:Fin d=>‖A (Pi.single j (1:ℝ))‖^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ j)
      _ = _ := by simp
  exact ((sq_le_sq₀ (by positivity) (by positivity)).mpr hs).trans_eq (by rw [mul_pow,Real.sq_sqrt hS])

#print axioms cartesian_basis_expand
#print axioms cartesian_opnorm_le_sum
#print axioms cartesian_opnorm_sq_le_sum_sq
end GarrigueFull
