import ASEPActualPalmMarkedFullCountCompensation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedHistoryEval (S:Finset NNReal) (hS:S.Nonempty)
    (a:ActualPalmMarkedRealTimePath):Fin (actualPalmMarkedTimeSize S+1)→ActualPalmMarkedState:=
  fun j=>actualPalmMarkedJointRegularization a (actualPalmMarkedTimeGrid S hS j)

theorem actualPalmMarkedHistoryEvalMeasurable (S:Finset NNReal) (hS:S.Nonempty):
    Measurable (actualPalmMarkedHistoryEval S hS):=
  measurable_pi_lambda _ fun _=>actualPalmMarkedJointRegularizationMeasurable _

def actualPalmMarkedPastEvents (s:NNReal):Set (Set ActualPalmMarkedRealTimePath):=
  {B| ∃(S:Finset NNReal) (hs:s∈S), (∀r∈S,r≤s)∧
    ∃A:Set (Fin (actualPalmMarkedTimeSize S+1)→ActualPalmMarkedState),MeasurableSet A∧
      B=actualPalmMarkedHistoryEval S ⟨s,hs⟩ ⁻¹' A}

theorem actualPalmMarkedPastEventsMeasurable (s:NNReal) (B:Set ActualPalmMarkedRealTimePath)
    (hB:B∈actualPalmMarkedPastEvents s):MeasurableSet B:=by
  obtain ⟨S,hs,hS,A,hA,rfl⟩:=hB
  exact hA.preimage (actualPalmMarkedHistoryEvalMeasurable S _)

theorem actualPalmMarkedPastEventsUniv (s:NNReal):Set.univ∈actualPalmMarkedPastEvents s:=by
  refine ⟨{s},Finset.mem_singleton_self _,?_,Set.univ,MeasurableSet.univ,?_⟩
  · intro r hr;rw [Finset.mem_singleton.mp hr]
  · simp

theorem actualPalmMarkedHistoryEvalRestriction (S T:Finset NNReal) (hS:S.Nonempty) (hT:T.Nonempty)
    (h: S⊆T) (a:ActualPalmMarkedRealTimePath):
    actualPalmMarkedHistoryEval S hS a=(actualPalmMarkedHistoryEval T hT a)∘actualPalmMarkedTimeSetEmbedding S T hS hT h:=by
  funext j
  unfold actualPalmMarkedHistoryEval
  rw [Function.comp_apply,actualPalmMarkedTimeSetEmbeddingExact]

theorem actualPalmMarkedPastEventsPiSystem (s:NNReal):IsPiSystem (actualPalmMarkedPastEvents s):=by
  intro B hB C hC _
  obtain ⟨S,hs,hS,A,hA,rfl⟩:=hB
  obtain ⟨T,ht,hT,D,hD,rfl⟩:=hC
  let U:=S∪T
  have hu:s∈U:=Finset.mem_union_left _ hs
  let e:=actualPalmMarkedTimeSetEmbedding S U ⟨s,hs⟩ ⟨s,hu⟩ (Finset.subset_union_left)
  let f:=actualPalmMarkedTimeSetEmbedding T U ⟨s,ht⟩ ⟨s,hu⟩ (Finset.subset_union_right)
  let A':Set (Fin (actualPalmMarkedTimeSize U+1)→ActualPalmMarkedState):=(fun x=>x∘e) ⁻¹' A
  let D':Set (Fin (actualPalmMarkedTimeSize U+1)→ActualPalmMarkedState):=(fun x=>x∘f) ⁻¹' D
  have hA':MeasurableSet A':=hA.preimage (measurable_pi_lambda _ fun i=>measurable_pi_apply (e i))
  have hD':MeasurableSet D':=hD.preimage (measurable_pi_lambda _ fun i=>measurable_pi_apply (f i))
  refine ⟨U,hu,?_,A'∩D',hA'.inter hD',?_⟩
  · intro r hr
    rcases Finset.mem_union.mp hr with h|h
    · exact hS r h
    · exact hT r h
  · ext a
    change (actualPalmMarkedHistoryEval S _ a∈A∧actualPalmMarkedHistoryEval T _ a∈D)↔
      ((actualPalmMarkedHistoryEval U _ a)∘e∈A∧(actualPalmMarkedHistoryEval U _ a)∘f∈D)
    rw [actualPalmMarkedHistoryEvalRestriction S U _ _ Finset.subset_union_left,
      actualPalmMarkedHistoryEvalRestriction T U _ _ Finset.subset_union_right]

def actualPalmMarkedNaturalPast (s:NNReal):MeasurableSpace ActualPalmMarkedRealTimePath:=
  MeasurableSpace.generateFrom (actualPalmMarkedPastEvents s)

theorem actualPalmMarkedNaturalPastLE (s:NNReal):
    actualPalmMarkedNaturalPast s≤(inferInstance:MeasurableSpace ActualPalmMarkedRealTimePath):=
  MeasurableSpace.generateFrom_le (actualPalmMarkedPastEventsMeasurable s)

theorem actualPalmMarkedPastEventsMono:Monotone actualPalmMarkedPastEvents:=by
  intro s t hst B hB
  obtain ⟨S,hs,hS,A,hA,rfl⟩:=hB
  let T:=insert t S
  have ht:t∈T:=Finset.mem_insert_self _ _
  let e:=actualPalmMarkedTimeSetEmbedding S T ⟨s,hs⟩ ⟨t,ht⟩ (Finset.subset_insert _ _)
  let A':Set (Fin (actualPalmMarkedTimeSize T+1)→ActualPalmMarkedState):=(fun x=>x∘e) ⁻¹' A
  have hA':MeasurableSet A':=hA.preimage (measurable_pi_lambda _ fun i=>measurable_pi_apply (e i))
  refine ⟨T,ht,?_,A',hA',?_⟩
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact le_rfl
    · exact (hS r hr).trans hst
  · ext a
    change actualPalmMarkedHistoryEval S _ a∈A↔(actualPalmMarkedHistoryEval T _ a)∘e∈A
    rw [actualPalmMarkedHistoryEvalRestriction S T _ _ (Finset.subset_insert _ _)]

theorem actualPalmMarkedNaturalPastMono:Monotone actualPalmMarkedNaturalPast:=by
  intro s t hst
  exact MeasurableSpace.generateFrom_mono (actualPalmMarkedPastEventsMono hst)

#print axioms actualPalmMarkedHistoryEvalMeasurable
#print axioms actualPalmMarkedPastEventsMeasurable
#print axioms actualPalmMarkedPastEventsUniv
#print axioms actualPalmMarkedHistoryEvalRestriction
#print axioms actualPalmMarkedPastEventsPiSystem
#print axioms actualPalmMarkedNaturalPastLE
#print axioms actualPalmMarkedPastEventsMono
#print axioms actualPalmMarkedNaturalPastMono
end
end ASEPTwoPin
