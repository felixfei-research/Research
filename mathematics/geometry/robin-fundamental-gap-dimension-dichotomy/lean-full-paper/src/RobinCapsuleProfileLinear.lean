import RobinCapsuleMeanVariance
import RobinCapsuleRelativeTrial
import RobinCapsuleIntervalForm
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2000000
def capUnweight (d:ℕ) (ε β:ℝ) (g:Ambient d→ℝ):Ambient d→ℝ:=
  fun z=>g z/capWeight (capTransverseIndices d) ε (ε*β) z
theorem cap_unweight_smooth (d:ℕ) (ε β:ℝ) {g:Ambient d→ℝ} (hg:ContDiff ℝ 1 g):
    ContDiff ℝ 1 (capUnweight d ε β g):=hg.div ((cap_weight_smooth _ _ _).of_le (by simp)) (fun z=>(cap_weight_pos _ _ _ z).ne')
theorem cap_unweight_inverse (d:ℕ) (ε β:ℝ) (g:Ambient d→ℝ):
    (fun z=>capWeight (capTransverseIndices d) ε (ε*β) z*capUnweight d ε β g z)=g := by
  funext z
  unfold capUnweight
  field_simp [(cap_weight_pos _ _ _ z).ne']
theorem cap_unweight_combo (d N:ℕ) (ε β:ℝ) (f:Fin N→Ambient d→ℝ) (a:Fin N→ℝ):
    capUnweight d ε β (smoothCombination f a)=smoothCombination (fun i=>capUnweight d ε β (f i)) a := by
  funext z
  unfold capUnweight smoothCombination
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  ring
theorem cap_profile_combo (d N:ℕ) (ε:ℝ) {f:Fin N→Ambient d→ℝ} (hf:∀ i,ContDiff ℝ 1 (f i)) (a:Fin N→ℝ):
    (capCrossMean d ε (smoothCombination f a))∘capIntervalCoord=
      smoothCombination (fun i=>(capCrossMean d ε (f i))∘capIntervalCoord) a := by
  funext z
  unfold capCrossMean smoothCombination
  simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [integral_finset_sum,Finset.sum_div]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_const_mul]
    ring
  · intro i hi
    exact (ContinuousOn.integrableOn_compact (isCompact_closedBall (0:CrossSection d) 1)
      (continuous_const.mul (cap_cross_chart_smooth d ε _ (hf i)).continuous).continuousOn).mono_set ball_subset_closedBall
#print axioms cap_unweight_smooth
#print axioms cap_unweight_inverse
#print axioms cap_unweight_combo
#print axioms cap_profile_combo
end RobinFull
