import RobinCapsuleSmoothTrials
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
variable {dim:ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1100000
theorem robin_smooth_relative_trial (K:CenteredRegion dim) {β:ℝ} (hβ:0≤β) (k:ℕ) {E:ℝ}
    (hE:robinEigenvalue K β k<E):
    ∃ f:Fin (k+1)→Point dim→ℝ,∃ hf:∀ i,ContDiff ℝ 1 (f i),
      (∀ a,a≠0→0<‖H1Mass K.region (H1SmoothValue K.region (smoothCombination f a) (smooth_combination_smooth hf a))‖^2) ∧
      (∀ a,robinActualQ K β (H1SmoothValue K.region (smoothCombination f a) (smooth_combination_smooth hf a))≤
        E*‖H1Mass K.region (H1SmoothValue K.region (smoothCombination f a) (smooth_combination_smooth hf a))‖^2) := by
  let L:=robinEigenvalue K β k
  have hL:0≤L:=robin_eigenvalue_nonnegative K hβ k
  have hE0:0<E:=hL.trans_lt hE
  let δ:ℝ:=min (1/2) ((E-L)/(2*(1+E)))
  have hδ:0<δ:=lt_min (by norm_num) (div_pos (sub_pos.mpr hE) (by positivity))
  have hδ1:δ<1:=(min_le_left _ _).trans_lt (by norm_num)
  have hδE:δ*(1+E)≤(E-L)/2:=by
    have H:=mul_le_mul_of_nonneg_right (min_le_right (1/2) ((E-L)/(2*(1+E)))) (by positivity:0≤1+E)
    apply H.trans_eq
    field_simp
  obtain ⟨f,hf,hM,hQ⟩:=robin_smooth_trial_exists K hβ k hδ hδ1
  refine ⟨f,hf,?_,?_⟩
  · intro a ha
    exact (mul_pos (sub_pos.mpr hδ1) (coefficient_energy_positive ha)).trans_le (hM a)
  · intro a
    apply (hQ a).trans
    have H: L+δ≤E*(1-δ):=by linarith
    have hA:0≤coefficientEnergy a:=Finset.sum_nonneg fun _ _=>sq_nonneg _
    exact (mul_le_mul_of_nonneg_right H hA).trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (hM a) hE0.le)
#print axioms robin_smooth_relative_trial
end RobinFull
