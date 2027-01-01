import RobinScalePhysicalTrial
import RobinPhysicalEigenMinmax
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem robin_eigenvalue_scale (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim) {β : ℝ} (hβ : 0≤β) (k : ℕ) :
    robinEigenvalue (scaledCentered K a ha) β k = a⁻¹^2*robinEigenvalue K (a*β) k := by
  let D := scaledCentered K a ha
  let c := a⁻¹^2
  let x := robinEigenvalue K (a*β) k
  let y := robinEigenvalue D β k
  have hc : 0<c := by dsimp [c]; positivity
  have hx : 0≤x := robin_eigenvalue_nonnegative K (mul_nonneg ha.le hβ) k
  have hy : 0≤y := robin_eigenvalue_nonnegative D hβ k
  have h₁ : y≤c*x := by
    have H := (robin_physical_trial_iff K (mul_nonneg ha.le hβ) k hx).2 (le_refl x)
    have H' := (robin_scale_trial K a ha hd β x (k+1)).1 H
    exact (robin_physical_trial_iff D hβ k (mul_nonneg hc.le hx)).1 H'
  have h₂ : c*x≤y := by
    have H := (robin_physical_trial_iff D hβ k hy).2 (le_refl y)
    have he : c*(y/c)=y := by field_simp
    have H' : RobinPhysicalTrial D β (c*(y/c)) (k+1) := he.symm ▸ H
    have H₀ := (robin_scale_trial K a ha hd β (y/c) (k+1)).2 H'
    have hx' : x≤y/c := (robin_physical_trial_iff K (mul_nonneg ha.le hβ) k (div_nonneg hy hc.le)).1 H₀
    exact (mul_le_mul_of_nonneg_left hx' hc.le).trans_eq he
  exact le_antisymm h₁ h₂
#print axioms robin_eigenvalue_scale
end RobinFull
