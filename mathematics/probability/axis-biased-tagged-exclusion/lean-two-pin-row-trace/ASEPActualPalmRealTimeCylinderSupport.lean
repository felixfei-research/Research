import ASEPActualPalmFiniteTimeSet
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
abbrev ActualPalmRealTimePath:=(ℝ×Site)→Bool

def actualPalmRealTimeFill (s:Finset ℝ) (hs:s.Nonempty)
    (a:Fin (actualPalmTimeSize s+1)→ActualPalmConfig):ActualPalmRealTimePath:=
  fun k=>if h:k.1∈s then a ((actualPalmTimeIso s hs).symm ⟨k.1,h⟩) k.2 else false

theorem actualPalmRealTimeFillMeasurable (s:Finset ℝ) (hs:s.Nonempty):
    Measurable (actualPalmRealTimeFill s hs):=by
  apply measurable_pi_lambda
  intro k
  by_cases h:k.1∈s
  · simp [actualPalmRealTimeFill,h]
    exact (measurable_pi_apply k.2).comp (measurable_pi_apply _)
  · simp [actualPalmRealTimeFill,h]

def actualPalmRealTimeRestrict (s:Finset ℝ) (hs:s.Nonempty)
    (a:ActualPalmRealTimePath):Fin (actualPalmTimeSize s+1)→ActualPalmConfig:=
  fun i x=>a (actualPalmTimeGrid s hs i,x)

theorem actualPalmRealTimeRestrictMeasurable (s:Finset ℝ) (hs:s.Nonempty):
    Measurable (actualPalmRealTimeRestrict s hs):=
  measurable_pi_lambda _ fun i=>measurable_pi_lambda _ fun x=>measurable_pi_apply _

theorem actualPalmRealTimeRestrictFill (s:Finset ℝ) (hs:s.Nonempty)
    (a:Fin (actualPalmTimeSize s+1)→ActualPalmConfig):
    actualPalmRealTimeRestrict s hs (actualPalmRealTimeFill s hs a)=a:=by
  funext i x
  have h:actualPalmTimeGrid s hs i∈s:=Finset.orderEmbOfFin_mem s (actualPalmTimeCard s hs) i
  unfold actualPalmRealTimeRestrict actualPalmRealTimeFill
  change (if h:actualPalmTimeGrid s hs i∈s then _ else false)=_
  rw [dif_pos h]
  congr 2
  apply (actualPalmTimeIso s hs).injective
  rw [OrderIso.apply_symm_apply]
  apply Subtype.ext
  exact actualPalmTimeGridIso s hs i

def ActualPalmRealTimeSupport (s:Finset ℝ) (A:Set ActualPalmRealTimePath):Prop:=
  ∀a b:ActualPalmRealTimePath,(∀k:ℝ×Site,k.1∈s→a k=b k)→(a∈A↔b∈A)

theorem actualPalmRealTimeSupportExists (A:Set ActualPalmRealTimePath) (hA:ActualBoolCylinderSet A):
    ∃s:Finset ℝ,s.Nonempty∧ActualPalmRealTimeSupport s A:=by
  obtain ⟨V,hV⟩:=hA
  refine ⟨insert 0 (V.image Prod.fst),⟨0,Finset.mem_insert_self _ _⟩,?_⟩
  intro a b h
  exact hV a b (fun k hk=>h k (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)))

theorem actualPalmRealTimeSupportMono (s S:Finset ℝ) (h:s⊆S) (A:Set ActualPalmRealTimePath)
    (hA:ActualPalmRealTimeSupport s A):ActualPalmRealTimeSupport S A:=
  fun a b hab=>hA a b (fun k hk=>hab k (h hk))

theorem actualPalmRealTimeFillConsistent (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s S:Finset ℝ) (hs:s.Nonempty) (hS:S.Nonempty) (h:s⊆S) (A:Set ActualPalmRealTimePath)
    (hA:MeasurableSet A) (hAs:ActualPalmRealTimeSupport s A):
    actualPalmTimeSetLaw ρ hρ hρ1 p hp s hs (actualPalmRealTimeFill s hs ⁻¹' A)=
    actualPalmTimeSetLaw ρ hρ hρ1 p hp S hS (actualPalmRealTimeFill S hS ⁻¹' A):=by
  rw [←actualPalmTimeSetLawRestrict ρ hρ hρ1 p hp s S hs hS h]
  have hm:Measurable (fun a:Fin (actualPalmTimeSize S+1)→ActualPalmConfig=>a∘actualPalmTimeSetEmbedding s S hs hS h):=
    measurable_pi_lambda _ fun i=>measurable_pi_apply _
  rw [Measure.map_apply hm (hA.preimage (actualPalmRealTimeFillMeasurable s hs))]
  congr 1
  ext a
  change actualPalmRealTimeFill s hs (a∘actualPalmTimeSetEmbedding s S hs hS h)∈A ↔actualPalmRealTimeFill S hS a∈A
  apply hAs
  intro k hk
  unfold actualPalmRealTimeFill
  rw [dif_pos hk,dif_pos (h hk)]
  congr 2
  apply (actualPalmTimeIso S hS).injective
  rw [OrderIso.apply_symm_apply]
  apply Subtype.ext
  rw [←actualPalmTimeGridIso,actualPalmTimeSetEmbeddingExact,actualPalmTimeGridIso,OrderIso.apply_symm_apply]

#print axioms actualPalmRealTimeFillMeasurable
#print axioms actualPalmRealTimeRestrictMeasurable
#print axioms actualPalmRealTimeRestrictFill
#print axioms actualPalmRealTimeSupportExists
#print axioms actualPalmRealTimeSupportMono
#print axioms actualPalmRealTimeFillConsistent
end
end ASEPTwoPin
