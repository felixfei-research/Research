import ASEPFiniteRangeDirectionTestGenerator
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeCycleDirectionArrowSupport {ι:Type*} [Fintype ι]
    (v:ι↪Site) (e:ι≃ι) (V:Finset Site) (f:ActualPalmObservable) (hf:actualPalmObservableSupport V f)
    (i:ι) (x:Option Site) (hx:∀a,x=some a→a∈actualPalmBulkAffectedSites V (v (e i)-v i)):
    actualPalmObservableSupport (asepFiniteRangeCyclePlacementSupport v e (asepFiniteRangeCyclePlacements v e V) V)
      (fun η=>f (asepFiniteRangeArrowUpdate (v (e i)-v i,x) η)-f η):=by
  let B:=asepFiniteRangeCyclePlacements v e V
  let W:=asepFiniteRangeCyclePlacementSupport v e B V
  intro η ξ h
  dsimp only
  have Hf:=hf η ξ (fun y hy=>h y (Finset.mem_union_left _ hy))
  cases x with
  | none=>
    have H:=asepFiniteRangeCyclePlacementArrowSupport v e B V (v i) (asepFiniteRangeCyclePlacementVertex v e V i) i
    have H0:asepFiniteRangeAbsoluteArrowMark (v i) (v i) (v (e i))=(v (e i)-v i,none):=by simp [asepFiniteRangeAbsoluteArrowMark]
    rw [H0] at H
    rw [Hf]
    congr 1
    exact asepFiniteRangeArrowUpdateSupportCorrect V _ f hf η ξ (fun y hy=>h y (H hy))
  | some x=>
    by_cases h0:x=0
    · subst x
      simp [asepFiniteRangeArrowUpdate,asepFiniteRangeArrowGate,actualPalmBulkGate]
    · have hb:v i-x∈B:=Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
        ⟨x,Finset.mem_insert_of_mem (hx x rfl),rfl⟩⟩
      have H:=asepFiniteRangeCyclePlacementArrowSupport v e B V (v i-x) hb i
      have he:v i-(v i-x)=x:=by abel
      have he':v i≠v i-x:=fun h=>h0 (by rw [←he,←h,sub_self])
      have H0:asepFiniteRangeAbsoluteArrowMark (v i-x) (v i) (v (e i))=(v (e i)-v i,some x):=by simp [asepFiniteRangeAbsoluteArrowMark,he,he']
      rw [H0] at H
      rw [Hf]
      congr 1
      exact asepFiniteRangeArrowUpdateSupportCorrect V _ f hf η ξ (fun y hy=>h y (H hy))

theorem asepFiniteRangeCycleDirectionPairSupport {ι:Type*} [Fintype ι]
    (v:ι↪Site) (e:ι≃ι) (V:Finset Site) (f g:ActualPalmObservable) (hf:actualPalmObservableSupport V f) (hg:actualPalmObservableSupport V g) (i:ι):
    actualPalmObservableSupport (asepFiniteRangeCyclePlacementSupport v e (asepFiniteRangeCyclePlacements v e V) V)
      (fun η=>asepFiniteRangeDirectionTestSum V (v (e i)-v i) g η (fun a=>star (f η)*a)):=by
  intro η ξ h
  unfold asepFiniteRangeDirectionTestSum
  dsimp only
  rw [hf η ξ (fun y hy=>h y (Finset.mem_union_left _ hy))]
  have H0:=asepFiniteRangeCycleDirectionArrowSupport v e V g hg i none (by simp) η ξ h
  dsimp only at H0
  rw [H0]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  have H:=asepFiniteRangeCycleDirectionArrowSupport v e V g hg i (some x) (by intro a ha;cases ha;exact hx) η ξ h
  dsimp only at H
  rw [H]

#print axioms asepFiniteRangeCycleDirectionArrowSupport
#print axioms asepFiniteRangeCycleDirectionPairSupport
end
end ASEPTwoPin
