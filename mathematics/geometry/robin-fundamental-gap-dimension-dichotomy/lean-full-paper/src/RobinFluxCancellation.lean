import RobinPhysicalMultiplierPairs
import RobinInteriorWeakHelmholtz
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal InnerProductSpace Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1200000
theorem mul_H1_partial_map (K : Region dim) (m : SmoothMultiplier dim) (u : H1 K) (i : Fin dim) :
    partialMap K.carrier i (mulH1 K m u).val=
      mulBulkMass K m (partialMap K.carrier i u.val)+mulBulkDerivative K m i (massMap K.carrier u.val) :=
  mul_bulk_partial_map K m u.val i
theorem mul_H1_mass_map (K : Region dim) (m : SmoothMultiplier dim) (u : H1 K) :
    H1Mass K (mulH1 K m u)=mulBulkMass K m (H1Mass K u) :=
  mul_bulk_mass_map K m u.val
theorem robin_gradient_flux_difference (K : CenteredRegion dim) (β : ℝ) (m : SmoothMultiplier dim)
    (u v : H1 K.region) :
    robinBilinear K β u (mulH1 K.region m v)-robinBilinear K β v (mulH1 K.region m u)=
      ∑ i : Fin dim, (⟪partialMap K.region.carrier i u.val,mulBulkDerivative K.region m i (massMap K.region.carrier v.val)⟫_ℝ -
        ⟪partialMap K.region.carrier i v.val,mulBulkDerivative K.region m i (massMap K.region.carrier u.val)⟫_ℝ) := by
  unfold robinBilinear
  rw [mul_H1_trace,mul_H1_trace,mul_trace_inner_swap K m (H1Trace K u) (H1Trace K v)]
  simp_rw [mul_H1_partial_map,inner_add_right]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have H : (∑ i : Fin dim,⟪partialMap K.region.carrier i u.val,mulBulkMass K.region m (partialMap K.region.carrier i v.val)⟫_ℝ)=
      ∑ i : Fin dim,⟪partialMap K.region.carrier i v.val,mulBulkMass K.region m (partialMap K.region.carrier i u.val)⟫_ℝ := by
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_bulk_mass_inner_swap K.region m _ _
  rw [H]
  ring

theorem robin_weak_flux (K : CenteredRegion dim) {β lam₁ lam₂ : ℝ} (m : SmoothMultiplier dim)
    {u v : H1 K.region} (hu : WeakRobinEigen K β lam₁ u) (hv : WeakRobinEigen K β lam₂ v) :
    (∑ i : Fin dim, (⟪partialMap K.region.carrier i u.val,mulBulkDerivative K.region m i (H1Mass K.region v)⟫_ℝ -
        ⟪partialMap K.region.carrier i v.val,mulBulkDerivative K.region m i (H1Mass K.region u)⟫_ℝ)) =
      (lam₁-lam₂)*⟪H1Mass K.region u,mulBulkMass K.region m (H1Mass K.region v)⟫_ℝ := by
  have H := robin_gradient_flux_difference K β m u v
  rw [hu (mulH1 K.region m v),hv (mulH1 K.region m u),mul_H1_mass_map,mul_H1_mass_map,
    mul_bulk_mass_inner_swap K.region m (H1Mass K.region v) (H1Mass K.region u)] at H
  change _ = (∑ i : Fin dim, (⟪partialMap K.region.carrier i u.val,mulBulkDerivative K.region m i (H1Mass K.region v)⟫_ℝ -
    ⟪partialMap K.region.carrier i v.val,mulBulkDerivative K.region m i (H1Mass K.region u)⟫_ℝ)) at H
  rw [←H]
  ring
#print axioms robin_gradient_flux_difference
#print axioms robin_weak_flux
end RobinFull
