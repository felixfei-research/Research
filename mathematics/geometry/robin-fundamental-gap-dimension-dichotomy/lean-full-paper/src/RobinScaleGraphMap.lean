import RobinClosureTransfer
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 600000


theorem scale_graph_H1_mem (K : Region dim) (a : ℝ) (ha : 0<a) (u : H1 K) :
    scaleBulkGraph K a ha u.val∈H1 (scaledRegion K a ha) := by
  let D := scaledRegion K a ha
  let T : BulkGraph K.carrier →L[ℝ] BulkGraph D.carrier := scaleBulkGraph K a ha
  have hSub : MapsTo T (smoothCore K : Set (BulkGraph K.carrier))
      (closure (smoothCore D : Set (BulkGraph D.carrier))) := by
    intro v hv
    rcases hv with ⟨f,hf,rfl⟩
    have he : T (regionJet K f hf)=regionJet D (scaleSmoothFun a f) (scale_smooth_contDiff a hf) :=
      scale_graph_smooth K a ha hf
    exact he.symm ▸ subset_closure (show regionJet D (scaleSmoothFun a f) (scale_smooth_contDiff a hf) ∈
      (smoothCore D : Set (BulkGraph D.carrier)) from ⟨scaleSmoothFun a f,scale_smooth_contDiff a hf,rfl⟩)
  exact closed_transfer (smoothCore K : Set (BulkGraph K.carrier))
    (smoothCore D : Set (BulkGraph D.carrier)) T T.continuous hSub u.property

def scaleH1 (K : Region dim) (a : ℝ) (ha : 0<a) : H1 K→L[ℝ] H1 (scaledRegion K a ha) :=
  ((scaleBulkGraph K a ha).comp (H1 K).subtypeL).codRestrict _ (scale_graph_H1_mem K a ha)

#print axioms scale_graph_H1_mem
end RobinFull
