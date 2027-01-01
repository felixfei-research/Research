import RobinPhysicalFormMatrices
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem coefficient_energy_positive {N : ℕ} {a : Fin N→ℝ} (ha : a≠0) : 0<coefficientEnergy a := by
  obtain ⟨i,hi⟩ : ∃ i,a i≠0 := by by_contra! H; exact ha (funext H)
  exact (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun j _=>sq_nonneg (a j)) (Finset.mem_univ i))
theorem robin_matrix_trial_perturb (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β) (k : ℕ)
    (u : Fin (k+1)→H1 K.region) {m E : ℝ} (hm : 0<m) (hE : 0≤E)
    (hMass : ∀ a,m*coefficientEnergy a≤matrixForm (fun i j=>⟪H1Mass K.region (u i),H1Mass K.region (u j)⟫_ℝ) a)
    (hForm : ∀ a,matrixForm (fun i j=>robinBilinear K β (u i) (u j)) a≤E*coefficientEnergy a) :
    robinEigenvalue K β k≤E/m := by
  apply robin_nonorthogonal_trial K hβ k (div_nonneg hE hm.le) u
  · intro a ha hz
    have H := hMass a
    rw [←robin_mass_matrix,hz,map_zero,norm_zero] at H
    exact (not_le.mpr (mul_pos hm (coefficient_energy_positive ha))) (by simpa using H)
  · intro a
    have H := hMass a
    rw [←robin_mass_matrix] at H
    have H' := hForm a
    rw [←robin_form_matrix] at H'
    apply H'.trans
    have H'' := mul_le_mul_of_nonneg_left H (div_nonneg hE hm.le)
    rw [←mul_assoc,div_mul_cancel₀ E hm.ne'] at H''
    exact H''
#print axioms coefficient_energy_positive
#print axioms robin_matrix_trial_perturb
end RobinFull
