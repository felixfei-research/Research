import RobinThinReflectionEigen
import RobinFirstRayleighActual
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem weak_robin_eigen_Q (K : CenteredRegion dim) {β E : ℝ}
    {u : H1 K.region} (hu : WeakRobinEigen K β E u) :
    robinActualQ K β u=E*‖H1Mass K.region u‖^2 := by
  have H:=hu u
  unfold robinBilinear at H
  simpa only [real_inner_self_eq_norm_sq,robinActualQ] using H
theorem robin_bilinear_smul (K : CenteredRegion dim) (β a b : ℝ) (u v : H1 K.region) :
    robinBilinear K β (a•u) (b•v)=a*b*robinBilinear K β u v := by
  unfold robinBilinear
  change (∑ i : Fin dim,⟪partialMap K.region.carrier i (a•u.val),partialMap K.region.carrier i (b•v.val)⟫_ℝ)+β*⟪H1Trace K (a•u),H1Trace K (b•v)⟫_ℝ=_
  simp_rw [map_smul,real_inner_smul_left,real_inner_smul_right]
  simp_rw [←mul_assoc,←Finset.mul_sum]
  ring
#print axioms weak_robin_eigen_Q
#print axioms robin_bilinear_smul
end RobinFull
