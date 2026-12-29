import ASEPActualPalmMarkedGridEmbedding
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedTimeSize (s:Finset NNReal):ℕ:=s.card-1

theorem actualPalmMarkedTimeCard (s:Finset NNReal) (hs:s.Nonempty):s.card=actualPalmMarkedTimeSize s+1:=by
  unfold actualPalmMarkedTimeSize
  have h:=Finset.card_pos.mpr hs
  omega

def actualPalmMarkedTimeIso (s:Finset NNReal) (hs:s.Nonempty):
    Fin (actualPalmMarkedTimeSize s+1) ≃o {t // t∈s}:=
  s.orderIsoOfFin (actualPalmMarkedTimeCard s hs)

def actualPalmMarkedTimeGrid (s:Finset NNReal) (hs:s.Nonempty):Fin (actualPalmMarkedTimeSize s+1)↪o NNReal:=
  s.orderEmbOfFin (actualPalmMarkedTimeCard s hs)

theorem actualPalmMarkedTimeGridIso (s:Finset NNReal) (hs:s.Nonempty) (i:Fin (actualPalmMarkedTimeSize s+1)):
    actualPalmMarkedTimeGrid s hs i=(actualPalmMarkedTimeIso s hs i).val:=rfl

def actualPalmMarkedTimeSetEmbedding (s S:Finset NNReal) (hs:s.Nonempty) (hS:S.Nonempty) (h:s⊆S):
    Fin (actualPalmMarkedTimeSize s+1)↪o Fin (actualPalmMarkedTimeSize S+1):=
  OrderEmbedding.ofStrictMono
    (fun i=>(actualPalmMarkedTimeIso S hS).symm ⟨actualPalmMarkedTimeGrid s hs i,h (Finset.orderEmbOfFin_mem _ _ _)⟩)
    (by
      intro i j hij
      apply (actualPalmMarkedTimeIso S hS).symm.strictMono
      exact (actualPalmMarkedTimeGrid s hs).strictMono hij)

theorem actualPalmMarkedTimeSetEmbeddingExact (s S:Finset NNReal) (hs:s.Nonempty) (hS:S.Nonempty) (h:s⊆S)
    (i:Fin (actualPalmMarkedTimeSize s+1)):
    actualPalmMarkedTimeGrid S hS (actualPalmMarkedTimeSetEmbedding s S hs hS h i)=actualPalmMarkedTimeGrid s hs i:=by
  rw [actualPalmMarkedTimeGridIso]
  change ((actualPalmMarkedTimeIso S hS) ((actualPalmMarkedTimeIso S hS).symm ⟨actualPalmMarkedTimeGrid s hs i,_⟩)).val=_
  rw [OrderIso.apply_symm_apply]

def actualPalmMarkedTimeSetLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s:Finset NNReal) (hs:s.Nonempty):Measure (Fin (actualPalmMarkedTimeSize s+1)→ActualPalmMarkedState):=
  actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp (actualPalmMarkedTimeSize s) (actualPalmMarkedTimeGrid s hs) (actualPalmMarkedTimeGrid s hs).monotone

theorem actualPalmMarkedTimeSetLawProbability (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s:Finset NNReal) (hs:s.Nonempty):IsProbabilityMeasure (actualPalmMarkedTimeSetLaw ρ hρ hρ1 p hp s hs):=
  actualPalmMarkedFiniteGridProbability ρ hρ hρ1 p hp _ _ _

theorem actualPalmMarkedTimeSetLawRestrict (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s S:Finset NNReal) (hs:s.Nonempty) (hS:S.Nonempty) (h:s⊆S):
    Measure.map (fun a:Fin (actualPalmMarkedTimeSize S+1)→ActualPalmMarkedState=>a∘actualPalmMarkedTimeSetEmbedding s S hs hS h)
      (actualPalmMarkedTimeSetLaw ρ hρ hρ1 p hp S hS)=actualPalmMarkedTimeSetLaw ρ hρ hρ1 p hp s hs:=by
  unfold actualPalmMarkedTimeSetLaw
  rw [actualPalmMarkedGridRestrict]
  congr 1
  funext i
  exact actualPalmMarkedTimeSetEmbeddingExact s S hs hS h i

#print axioms actualPalmMarkedTimeCard
#print axioms actualPalmMarkedTimeGridIso
#print axioms actualPalmMarkedTimeSetEmbeddingExact
#print axioms actualPalmMarkedTimeSetLawProbability
#print axioms actualPalmMarkedTimeSetLawRestrict
end
end ASEPTwoPin
