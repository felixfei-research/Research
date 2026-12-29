import ASEPFiniteRangeMarkedFullCountCompensation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedHistoryEval (D:Finset Site) (S:Finset NNReal) (hS:S.Nonempty)
    (a:(ASEPFiniteRangeMarkedRealTimePath D)):Fin (actualPalmMarkedTimeSize S+1)→(ASEPFiniteRangeMarkedState D):=
  fun j=>asepFiniteRangeMarkedJointRegularization D a (actualPalmMarkedTimeGrid S hS j)

theorem asepFiniteRangeMarkedHistoryEvalMeasurable (D:Finset Site) (S:Finset NNReal) (hS:S.Nonempty):
    Measurable (asepFiniteRangeMarkedHistoryEval D S hS):=
  measurable_pi_lambda _ fun _=>asepFiniteRangeMarkedJointRegularizationMeasurable D _

def asepFiniteRangeMarkedPastEvents (D:Finset Site) (s:NNReal):Set (Set (ASEPFiniteRangeMarkedRealTimePath D)):=
  {B| ∃(S:Finset NNReal) (hs:s∈S), (∀r∈S,r≤s)∧
    ∃A:Set (Fin (actualPalmMarkedTimeSize S+1)→(ASEPFiniteRangeMarkedState D)),MeasurableSet A∧
      B=asepFiniteRangeMarkedHistoryEval D S ⟨s,hs⟩ ⁻¹' A}

theorem asepFiniteRangeMarkedPastEventsMeasurable (D:Finset Site) (s:NNReal) (B:Set (ASEPFiniteRangeMarkedRealTimePath D))
    (hB:B∈asepFiniteRangeMarkedPastEvents D s):MeasurableSet B:=by
  obtain ⟨S,hs,hS,A,hA,rfl⟩:=hB
  exact hA.preimage (asepFiniteRangeMarkedHistoryEvalMeasurable D S _)

theorem asepFiniteRangeMarkedPastEventsUniv (D:Finset Site) (s:NNReal):Set.univ∈asepFiniteRangeMarkedPastEvents D s:=by
  refine ⟨{s},Finset.mem_singleton_self _,?_,Set.univ,MeasurableSet.univ,?_⟩
  · intro r hr;rw [Finset.mem_singleton.mp hr]
  · simp

theorem asepFiniteRangeMarkedHistoryEvalRestriction (D:Finset Site) (S T:Finset NNReal) (hS:S.Nonempty) (hT:T.Nonempty)
    (h: S⊆T) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    asepFiniteRangeMarkedHistoryEval D S hS a=(asepFiniteRangeMarkedHistoryEval D T hT a)∘actualPalmMarkedTimeSetEmbedding S T hS hT h:=by
  funext j
  unfold asepFiniteRangeMarkedHistoryEval
  rw [Function.comp_apply,actualPalmMarkedTimeSetEmbeddingExact]

theorem asepFiniteRangeMarkedPastEventsPiSystem (D:Finset Site) (s:NNReal):IsPiSystem (asepFiniteRangeMarkedPastEvents D s):=by
  intro B hB C hC _
  obtain ⟨S,hs,hS,A,hA,rfl⟩:=hB
  obtain ⟨T,ht,hT,E,hD,rfl⟩:=hC
  let U:=S∪T
  have hu:s∈U:=Finset.mem_union_left _ hs
  let e:=actualPalmMarkedTimeSetEmbedding S U ⟨s,hs⟩ ⟨s,hu⟩ (Finset.subset_union_left)
  let f:=actualPalmMarkedTimeSetEmbedding T U ⟨s,ht⟩ ⟨s,hu⟩ (Finset.subset_union_right)
  let A':Set (Fin (actualPalmMarkedTimeSize U+1)→(ASEPFiniteRangeMarkedState D)):=(fun x=>x∘e) ⁻¹' A
  let D':Set (Fin (actualPalmMarkedTimeSize U+1)→(ASEPFiniteRangeMarkedState D)):=(fun x=>x∘f) ⁻¹' E
  have hA':MeasurableSet A':=hA.preimage (measurable_pi_lambda _ fun i=>measurable_pi_apply (e i))
  have hD':MeasurableSet D':=hD.preimage (measurable_pi_lambda _ fun i=>measurable_pi_apply (f i))
  refine ⟨U,hu,?_,A'∩D',hA'.inter hD',?_⟩
  · intro r hr
    rcases Finset.mem_union.mp hr with h|h
    · exact hS r h
    · exact hT r h
  · ext a
    change (asepFiniteRangeMarkedHistoryEval D S _ a∈A∧asepFiniteRangeMarkedHistoryEval D T _ a∈E)↔
      ((asepFiniteRangeMarkedHistoryEval D U _ a)∘e∈A∧(asepFiniteRangeMarkedHistoryEval D U _ a)∘f∈E)
    rw [asepFiniteRangeMarkedHistoryEvalRestriction D S U _ _ Finset.subset_union_left,
      asepFiniteRangeMarkedHistoryEvalRestriction D T U _ _ Finset.subset_union_right]

def asepFiniteRangeMarkedNaturalPast (D:Finset Site) (s:NNReal):MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D):=
  MeasurableSpace.generateFrom (asepFiniteRangeMarkedPastEvents D s)

theorem asepFiniteRangeMarkedNaturalPastLE (D:Finset Site) (s:NNReal):
    asepFiniteRangeMarkedNaturalPast D s≤(inferInstance:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D)):=
  MeasurableSpace.generateFrom_le (asepFiniteRangeMarkedPastEventsMeasurable D s)

theorem asepFiniteRangeMarkedPastEventsMono (D:Finset Site):Monotone (asepFiniteRangeMarkedPastEvents D):=by
  intro s t hst B hB
  obtain ⟨S,hs,hS,A,hA,rfl⟩:=hB
  let T:=insert t S
  have ht:t∈T:=Finset.mem_insert_self _ _
  let e:=actualPalmMarkedTimeSetEmbedding S T ⟨s,hs⟩ ⟨t,ht⟩ (Finset.subset_insert _ _)
  let A':Set (Fin (actualPalmMarkedTimeSize T+1)→(ASEPFiniteRangeMarkedState D)):=(fun x=>x∘e) ⁻¹' A
  have hA':MeasurableSet A':=hA.preimage (measurable_pi_lambda _ fun i=>measurable_pi_apply (e i))
  refine ⟨T,ht,?_,A',hA',?_⟩
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact le_rfl
    · exact (hS r hr).trans hst
  · ext a
    change asepFiniteRangeMarkedHistoryEval D S _ a∈A↔(asepFiniteRangeMarkedHistoryEval D T _ a)∘e∈A
    rw [asepFiniteRangeMarkedHistoryEvalRestriction D S T _ _ (Finset.subset_insert _ _)]

theorem asepFiniteRangeMarkedNaturalPastMono (D:Finset Site):Monotone (asepFiniteRangeMarkedNaturalPast D):=by
  intro s t hst
  exact MeasurableSpace.generateFrom_mono (asepFiniteRangeMarkedPastEventsMono D hst)

#print axioms asepFiniteRangeMarkedHistoryEvalMeasurable
#print axioms asepFiniteRangeMarkedPastEventsMeasurable
#print axioms asepFiniteRangeMarkedPastEventsUniv
#print axioms asepFiniteRangeMarkedHistoryEvalRestriction
#print axioms asepFiniteRangeMarkedPastEventsPiSystem
#print axioms asepFiniteRangeMarkedNaturalPastLE
#print axioms asepFiniteRangeMarkedPastEventsMono
#print axioms asepFiniteRangeMarkedNaturalPastMono
end
end ASEPTwoPin
