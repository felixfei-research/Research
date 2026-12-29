import ASEPFiniteRangeMarkedMismatchMeshNull
import ASEPActualPalmMarkedMismatchMeshDetection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedMismatchDetected (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (N:ℕ) (t l r:NNReal)
    (ht:0<t) (hN:t≤N) (hl:l<t) (hr:t<r) (i:{z:Site // z∈D}) (x:Site)
    (hbad:∀v w:NNReal,l<v→v<t→t≤w→w<r→
      asepFiniteRangeMarkedJointRegularization D a w∈asepFiniteRangeMarkedJumpMismatchEvent D i x (asepFiniteRangeMarkedJointRegularization D a v)):
    ∃M:ℕ,a∈asepFiniteRangeMarkedEventualMismatchMesh D N M i x:=by
  obtain ⟨M,hM⟩:=actualPalmMarkedMeshStraddleEventually N t l r ht hN hl hr
  refine ⟨M,?_⟩
  unfold asepFiniteRangeMarkedEventualMismatchMesh
  refine Set.mem_iInter.mpr fun n=>Set.mem_iInter.mpr fun hn=>?_
  obtain ⟨k,hkl,hkt,hkt',hkr⟩:=hM n hn
  unfold asepFiniteRangeMarkedMismatchMeshEvent
  exact Set.mem_iUnion.mpr ⟨k,hbad _ _ hkl hkt hkt' hkr⟩

#print axioms asepFiniteRangeMarkedMismatchDetected
end
end ASEPTwoPin
