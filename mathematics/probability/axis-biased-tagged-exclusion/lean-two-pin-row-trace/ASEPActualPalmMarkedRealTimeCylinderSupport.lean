import ASEPActualPalmMarkedFiniteTimeSet
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
abbrev ActualPalmMarkedCodeIndex:=Site ⊕ (Fin 4×ℕ)
def actualPalmMarkedCode (z:ActualPalmMarkedState) (k:ActualPalmMarkedCodeIndex):Bool:=
  match k with
  | Sum.inl x=>z.1 x
  | Sum.inr ik=>decide (ik.2<z.2 ik.1)

theorem actualPalmMarkedCodeMeasurable (k:ActualPalmMarkedCodeIndex):Measurable (fun z:ActualPalmMarkedState=>actualPalmMarkedCode z k):=by
  cases k with
  | inl x=>exact (measurable_pi_apply x).comp measurable_fst
  | inr ik=>
    exact (measurable_of_countable (fun n:ℕ=>decide (ik.2<n))).comp ((measurable_pi_apply ik.1).comp measurable_snd)

abbrev ActualPalmMarkedRealTimePath:=(NNReal×ActualPalmMarkedCodeIndex)→Bool

def actualPalmMarkedRealTimeFill (s:Finset NNReal) (hs:s.Nonempty)
    (a:Fin (actualPalmMarkedTimeSize s+1)→ActualPalmMarkedState):ActualPalmMarkedRealTimePath:=
  fun k=>if h:k.1∈s then actualPalmMarkedCode (a ((actualPalmMarkedTimeIso s hs).symm ⟨k.1,h⟩)) k.2 else false

theorem actualPalmMarkedRealTimeFillMeasurable (s:Finset NNReal) (hs:s.Nonempty):
    Measurable (actualPalmMarkedRealTimeFill s hs):=by
  apply measurable_pi_lambda
  intro k
  by_cases h:k.1∈s
  · simp [actualPalmMarkedRealTimeFill,h]
    exact (actualPalmMarkedCodeMeasurable k.2).comp (measurable_pi_apply _)
  · simp [actualPalmMarkedRealTimeFill,h]

def ActualPalmMarkedRealTimeSupport (s:Finset NNReal) (A:Set ActualPalmMarkedRealTimePath):Prop:=
  ∀a b:ActualPalmMarkedRealTimePath,(∀k:NNReal×ActualPalmMarkedCodeIndex,k.1∈s→a k=b k)→(a∈A↔b∈A)

theorem actualPalmMarkedRealTimeSupportExists (A:Set ActualPalmMarkedRealTimePath) (hA:ActualBoolCylinderSet A):
    ∃s:Finset NNReal,s.Nonempty∧ActualPalmMarkedRealTimeSupport s A:=by
  obtain ⟨V,hV⟩:=hA
  refine ⟨insert 0 (V.image Prod.fst),⟨0,Finset.mem_insert_self _ _⟩,?_⟩
  intro a b h
  exact hV a b (fun k hk=>h k (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)))

theorem actualPalmMarkedRealTimeSupportMono (s S:Finset NNReal) (h:s⊆S) (A:Set ActualPalmMarkedRealTimePath)
    (hA:ActualPalmMarkedRealTimeSupport s A):ActualPalmMarkedRealTimeSupport S A:=
  fun a b hab=>hA a b (fun k hk=>hab k (h hk))

theorem actualPalmMarkedRealTimeFillConsistent (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s S:Finset NNReal) (hs:s.Nonempty) (hS:S.Nonempty) (h:s⊆S) (A:Set ActualPalmMarkedRealTimePath)
    (hA:MeasurableSet A) (hAs:ActualPalmMarkedRealTimeSupport s A):
    actualPalmMarkedTimeSetLaw ρ hρ hρ1 p hp s hs (actualPalmMarkedRealTimeFill s hs ⁻¹' A)=
    actualPalmMarkedTimeSetLaw ρ hρ hρ1 p hp S hS (actualPalmMarkedRealTimeFill S hS ⁻¹' A):=by
  rw [←actualPalmMarkedTimeSetLawRestrict ρ hρ hρ1 p hp s S hs hS h]
  have hm:Measurable (fun a:Fin (actualPalmMarkedTimeSize S+1)→ActualPalmMarkedState=>a∘actualPalmMarkedTimeSetEmbedding s S hs hS h):=
    measurable_pi_lambda _ fun i=>measurable_pi_apply _
  rw [Measure.map_apply hm (hA.preimage (actualPalmMarkedRealTimeFillMeasurable s hs))]
  congr 1
  ext a
  change actualPalmMarkedRealTimeFill s hs (a∘actualPalmMarkedTimeSetEmbedding s S hs hS h)∈A ↔actualPalmMarkedRealTimeFill S hS a∈A
  apply hAs
  intro k hk
  unfold actualPalmMarkedRealTimeFill
  rw [dif_pos hk,dif_pos (h hk)]
  apply congrArg (fun i=>actualPalmMarkedCode (a i) k.2)
  apply (actualPalmMarkedTimeIso S hS).injective
  rw [OrderIso.apply_symm_apply]
  apply Subtype.ext
  rw [←actualPalmMarkedTimeGridIso,actualPalmMarkedTimeSetEmbeddingExact,actualPalmMarkedTimeGridIso,OrderIso.apply_symm_apply]

#print axioms actualPalmMarkedRealTimeFillMeasurable
#print axioms actualPalmMarkedRealTimeSupportExists
#print axioms actualPalmMarkedRealTimeSupportMono
#print axioms actualPalmMarkedRealTimeFillConsistent
end
end ASEPTwoPin
