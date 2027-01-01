import RobinMulSmoothGraph
import RobinClosureTransfer
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 600000
theorem mul_H1_mem (K : Region dim) (m : SmoothMultiplier dim) (u : H1 K) :
    mulBulkGraph K m u.val∈H1 K := by
  let T : BulkGraph K.carrier →L[ℝ] BulkGraph K.carrier := mulBulkGraph K m
  have hSub : MapsTo T (smoothCore K : Set (BulkGraph K.carrier))
      (closure (smoothCore K : Set (BulkGraph K.carrier))) := by
    intro v hv
    rcases hv with ⟨f,hf,rfl⟩
    have he := mul_smooth_graph K m hf
    exact he.symm ▸ subset_closure (show regionJet K (fun z=>m.f z*f z) (m.diff.mul hf) ∈
       (smoothCore K : Set (BulkGraph K.carrier)) from ⟨_,m.diff.mul hf,rfl⟩)
  exact closed_transfer (smoothCore K : Set (BulkGraph K.carrier))
    (smoothCore K : Set (BulkGraph K.carrier)) T T.continuous hSub u.property
def mulH1 (K : Region dim) (m : SmoothMultiplier dim) : H1 K→L[ℝ]H1 K :=
  ((mulBulkGraph K m).comp (H1 K).subtypeL).codRestrict _ (mul_H1_mem K m)
theorem mul_H1_smooth (K : Region dim) (m : SmoothMultiplier dim) {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    mulH1 K m (H1SmoothValue K f hf)=H1SmoothValue K (fun z=>m.f z*f z) (m.diff.mul hf) := by
  apply Subtype.ext
  exact mul_smooth_graph K m hf
#print axioms mul_H1_mem
#print axioms mul_H1_smooth
end RobinFull
