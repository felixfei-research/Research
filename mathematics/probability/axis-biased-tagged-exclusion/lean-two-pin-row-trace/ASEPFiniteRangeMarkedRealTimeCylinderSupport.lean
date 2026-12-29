import ASEPFiniteRangeMarkedFiniteTimeSet
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
abbrev ASEPFiniteRangeMarkedCodeIndex (D:Finset Site):=Site ⊕ ({z:Site // z∈D}×ℕ)
def asepFiniteRangeMarkedCode (D:Finset Site) (z:(ASEPFiniteRangeMarkedState D)) (k:(ASEPFiniteRangeMarkedCodeIndex D)):Bool:=
  match k with
  | Sum.inl x=>z.1 x
  | Sum.inr ik=>decide (ik.2<z.2 ik.1)

theorem asepFiniteRangeMarkedCodeMeasurable (D:Finset Site) (k:(ASEPFiniteRangeMarkedCodeIndex D)):Measurable (fun z:(ASEPFiniteRangeMarkedState D)=>asepFiniteRangeMarkedCode D z k):=by
  cases k with
  | inl x=>exact (measurable_pi_apply x).comp measurable_fst
  | inr ik=>
    exact (measurable_of_countable (fun n:ℕ=>decide (ik.2<n))).comp ((measurable_pi_apply ik.1).comp measurable_snd)

abbrev ASEPFiniteRangeMarkedRealTimePath (D:Finset Site):=(NNReal×(ASEPFiniteRangeMarkedCodeIndex D))→Bool

def asepFiniteRangeMarkedRealTimeFill (D:Finset Site) (s:Finset NNReal) (hs:s.Nonempty)
    (a:Fin (actualPalmMarkedTimeSize s+1)→(ASEPFiniteRangeMarkedState D)):(ASEPFiniteRangeMarkedRealTimePath D):=
  fun k=>if h:k.1∈s then asepFiniteRangeMarkedCode D (a ((actualPalmMarkedTimeIso s hs).symm ⟨k.1,h⟩)) k.2 else false

theorem asepFiniteRangeMarkedRealTimeFillMeasurable (D:Finset Site) (s:Finset NNReal) (hs:s.Nonempty):
    Measurable (asepFiniteRangeMarkedRealTimeFill D s hs):=by
  apply measurable_pi_lambda
  intro k
  by_cases h:k.1∈s
  · simp [asepFiniteRangeMarkedRealTimeFill,h]
    exact (asepFiniteRangeMarkedCodeMeasurable D k.2).comp (measurable_pi_apply _)
  · simp [asepFiniteRangeMarkedRealTimeFill,h]

def ASEPFiniteRangeMarkedRealTimeSupport (D:Finset Site) (s:Finset NNReal) (A:Set (ASEPFiniteRangeMarkedRealTimePath D)):Prop:=
  ∀a b:(ASEPFiniteRangeMarkedRealTimePath D),(∀k:NNReal×(ASEPFiniteRangeMarkedCodeIndex D),k.1∈s→a k=b k)→(a∈A↔b∈A)

theorem asepFiniteRangeMarkedRealTimeSupportExists (D:Finset Site) (A:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hA:ActualBoolCylinderSet A):
    ∃s:Finset NNReal,s.Nonempty∧ASEPFiniteRangeMarkedRealTimeSupport D s A:=by
  obtain ⟨V,hV⟩:=hA
  refine ⟨insert 0 (V.image Prod.fst),⟨0,Finset.mem_insert_self _ _⟩,?_⟩
  intro a b h
  exact hV a b (fun k hk=>h k (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)))

theorem asepFiniteRangeMarkedRealTimeSupportMono (D:Finset Site) (s S:Finset NNReal) (h:s⊆S) (A:Set (ASEPFiniteRangeMarkedRealTimePath D))
    (hA:ASEPFiniteRangeMarkedRealTimeSupport D s A):ASEPFiniteRangeMarkedRealTimeSupport D S A:=
  fun a b hab=>hA a b (fun k hk=>hab k (h hk))

theorem asepFiniteRangeMarkedRealTimeFillConsistent (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (s S:Finset NNReal) (hs:s.Nonempty) (hS:S.Nonempty) (h:s⊆S) (A:Set (ASEPFiniteRangeMarkedRealTimePath D))
    (hA:MeasurableSet A) (hAs:ASEPFiniteRangeMarkedRealTimeSupport D s A):
    asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp s hs (asepFiniteRangeMarkedRealTimeFill D s hs ⁻¹' A)=
    asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp S hS (asepFiniteRangeMarkedRealTimeFill D S hS ⁻¹' A):=by
  rw [←asepFiniteRangeMarkedTimeSetLawRestrict D ρ hρ hρ1 p hp s S hs hS h]
  have hm:Measurable (fun a:Fin (actualPalmMarkedTimeSize S+1)→(ASEPFiniteRangeMarkedState D)=>a∘actualPalmMarkedTimeSetEmbedding s S hs hS h):=
    measurable_pi_lambda _ fun i=>measurable_pi_apply _
  rw [Measure.map_apply hm (hA.preimage (asepFiniteRangeMarkedRealTimeFillMeasurable D s hs))]
  congr 1
  ext a
  change asepFiniteRangeMarkedRealTimeFill D s hs (a∘actualPalmMarkedTimeSetEmbedding s S hs hS h)∈A ↔asepFiniteRangeMarkedRealTimeFill D S hS a∈A
  apply hAs
  intro k hk
  unfold asepFiniteRangeMarkedRealTimeFill
  rw [dif_pos hk,dif_pos (h hk)]
  apply congrArg (fun i=>asepFiniteRangeMarkedCode D (a i) k.2)
  apply (actualPalmMarkedTimeIso S hS).injective
  rw [OrderIso.apply_symm_apply]
  apply Subtype.ext
  rw [←actualPalmMarkedTimeGridIso,actualPalmMarkedTimeSetEmbeddingExact,actualPalmMarkedTimeGridIso,OrderIso.apply_symm_apply]

#print axioms asepFiniteRangeMarkedRealTimeFillMeasurable
#print axioms asepFiniteRangeMarkedRealTimeSupportExists
#print axioms asepFiniteRangeMarkedRealTimeSupportMono
#print axioms asepFiniteRangeMarkedRealTimeFillConsistent
end
end ASEPTwoPin
