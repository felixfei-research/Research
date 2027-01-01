import RobinInteriorWeakHelmholtz
import SemidiskRadialKernel
import SteklovEuclideanWeakEnergy
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal InnerProductSpace Topology ContDiff
namespace RobinFull
set_option maxHeartbeats 1600000

def robinPlaneCLE : Point 2 ≃L[ℝ] (ℝ×ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2=>ℝ)).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

theorem robin_plane_chart_apply (z : Point 2) :
    robinPlaneCLE z = SharpSteklov.euclideanCoordinates z := rfl

theorem robin_plane_axis (i : Fin 2) :
    robinPlaneCLE (EuclideanSpace.single i (1:ℝ))=SemidiskPhysical.axis i := by
  fin_cases i <;> rfl

theorem robin_plane_partial {f : (ℝ×ℝ)→ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 2) (z : Point 2) :
    bulkPartial i (f ∘ robinPlaneCLE) z =
      fderiv ℝ f (robinPlaneCLE z) (SemidiskPhysical.axis i) := by
  have H := ((hf.differentiable (by norm_num) (robinPlaneCLE z)).hasFDerivAt.comp z
    robinPlaneCLE.toContinuousLinearMap.hasFDerivAt).fderiv
  unfold bulkPartial
  rw [H,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,robin_plane_axis]

theorem robin_plane_lap {f : (ℝ×ℝ)→ℝ} (hf : ContDiff ℝ ∞ f) (z : Point 2) :
    bulkLap (f ∘ robinPlaneCLE) z = SemidiskPhysical.planarLaplacian f (robinPlaneCLE z) := by
  unfold bulkLap SemidiskPhysical.planarLaplacian
  apply Finset.sum_congr rfl
  intro i hi
  have H : bulkPartial i (f ∘ robinPlaneCLE) =
      (fun p=>fderiv ℝ f p (SemidiskPhysical.axis i)) ∘ robinPlaneCLE :=
    funext (robin_plane_partial (hf.of_le (by norm_num)) i)
  rw [H,robin_plane_partial ((SemidiskPhysical.contDiff_partial hf i).of_le (by norm_num))]

theorem robin_plane_volumePreserving : MeasurePreserving robinPlaneCLE :=
  SharpSteklov.euclideanCoordinates_volumePreserving

#print axioms robin_plane_lap
#print axioms robin_plane_volumePreserving
end RobinFull
