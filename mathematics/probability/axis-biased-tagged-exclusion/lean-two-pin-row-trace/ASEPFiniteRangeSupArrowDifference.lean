import ASEPFiniteRangeLocalCarreDuChamp
import ASEPActualPalmActualPhysicalArrowEnergyExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
def asepFiniteRangeSupArrowDifference (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (a:ASEPFiniteRangeArrowMark):actualPalmCylinderSupClosure:=
  actualPalmSupLocalObservable (asepFiniteRangeArrowUpdateSupport V a) (fun η=>F (asepFiniteRangeArrowUpdate a η)-F η)
    (fun η ξ h=>by
      change F (asepFiniteRangeArrowUpdate a η)-F η=F (asepFiniteRangeArrowUpdate a ξ)-F ξ
      have hu:F (asepFiniteRangeArrowUpdate a η)=F (asepFiniteRangeArrowUpdate a ξ):=asepFiniteRangeArrowUpdateSupportCorrect V a F hF η ξ h
      rw [hu,hF η ξ (fun x hx=>h x (Finset.mem_union_left _ hx))])
    (2*M) (fun η=>(norm_sub_le _ _).trans (by linarith [hM (asepFiniteRangeArrowUpdate a η),hM η]))

#print axioms asepFiniteRangeSupArrowDifference
end
end ASEPTwoPin
