import ASEPFiniteRangeCycleCommonSupportMean
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeCyclePlacementSupport {ι:Type*} [Fintype ι] (v:ι↪Site) (e:ι≃ι)
    (B V:Finset Site):Finset Site:=
  V∪(B.biUnion (fun b=>Finset.univ.biUnion (fun i=>asepFiniteRangeArrowUpdateSupport V (asepFiniteRangeAbsoluteArrowMark b (v i) (v (e i))))))

theorem asepFiniteRangeCyclePlacementArrowSupport {ι:Type*} [Fintype ι] (v:ι↪Site) (e:ι≃ι)
    (B V:Finset Site) (b:Site) (hb:b∈B) (i:ι):
    asepFiniteRangeArrowUpdateSupport V (asepFiniteRangeAbsoluteArrowMark b (v i) (v (e i)))⊆asepFiniteRangeCyclePlacementSupport v e B V:=by
  intro x hx
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩⟩)

theorem asepFiniteRangeCyclePlacementPairSupport {ι:Type*} [Fintype ι]
    (v:ι↪Site) (e:ι≃ι) (hne:∀i,v i≠v (e i)) (B V:Finset Site) (b:Site) (hb:b∈B)
    (f g:ActualPalmObservable) (hf:actualPalmObservableSupport V f) (hg:actualPalmObservableSupport V g):
    actualPalmObservableSupport (asepFiniteRangeCyclePlacementSupport v e B V) (asepFiniteRangeCyclePhysicalPairAt v e b f g):=by
  intro η ξ h
  have Hf:=hf η ξ (fun x hx=>h x (Finset.mem_union_left _ hx))
  have Hg:=hg η ξ (fun x hx=>h x (Finset.mem_union_left _ hx))
  unfold asepFiniteRangeCyclePhysicalPairAt
  rw [Hf]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [asepFiniteRangeAbsoluteArrowUpdateExact g b _ _ (hne i),asepFiniteRangeAbsoluteArrowUpdateExact g b _ _ (hne i),Hg]
  congr 1
  exact asepFiniteRangeArrowUpdateSupportCorrect V _ g hg η ξ (fun x hx=>h x (asepFiniteRangeCyclePlacementArrowSupport v e B V b hb i hx))

theorem asepFiniteRangeCyclePlacementEnergySupport {ι:Type*} [Fintype ι]
    (v:ι↪Site) (e:ι≃ι) (hne:∀i,v i≠v (e i)) (B V:Finset Site) (b:Site) (hb:b∈B)
    (f:ActualPalmObservable) (hf:actualPalmObservableSupport V f):
    actualPalmObservableSupport (asepFiniteRangeCyclePlacementSupport v e B V)
      (fun η=>(asepFiniteRangeCyclePhysicalEnergyAt v e b f η:ℂ)):=by
  intro η ξ h
  have Hf:=hf η ξ (fun x hx=>h x (Finset.mem_union_left _ hx))
  change (asepFiniteRangeCyclePhysicalEnergyAt v e b f η:ℂ)=(asepFiniteRangeCyclePhysicalEnergyAt v e b f ξ:ℂ)
  apply congrArg (fun x:ℝ=>(x:ℂ))
  unfold asepFiniteRangeCyclePhysicalEnergyAt
  apply Finset.sum_congr rfl
  intro i _
  rw [asepFiniteRangeAbsoluteArrowUpdateExact f b _ _ (hne i),asepFiniteRangeAbsoluteArrowUpdateExact f b _ _ (hne i),Hf]
  congr 3
  exact asepFiniteRangeArrowUpdateSupportCorrect V _ f hf η ξ (fun x hx=>h x (asepFiniteRangeCyclePlacementArrowSupport v e B V b hb i hx))

#print axioms asepFiniteRangeCyclePlacementPairSupport
#print axioms asepFiniteRangeCyclePlacementEnergySupport
end
end ASEPTwoPin
