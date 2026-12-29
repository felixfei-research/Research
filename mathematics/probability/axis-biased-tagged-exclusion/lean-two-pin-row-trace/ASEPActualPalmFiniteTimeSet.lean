import ASEPActualPalmGridEmbedding
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmTimeSize (s:Finset ℝ):ℕ:=s.card-1

theorem actualPalmTimeCard (s:Finset ℝ) (hs:s.Nonempty):s.card=actualPalmTimeSize s+1:=by
  unfold actualPalmTimeSize
  have h:=Finset.card_pos.mpr hs
  omega

def actualPalmTimeIso (s:Finset ℝ) (hs:s.Nonempty):
    Fin (actualPalmTimeSize s+1) ≃o {t // t∈s}:=
  s.orderIsoOfFin (actualPalmTimeCard s hs)

def actualPalmTimeGrid (s:Finset ℝ) (hs:s.Nonempty):Fin (actualPalmTimeSize s+1)↪o ℝ:=
  s.orderEmbOfFin (actualPalmTimeCard s hs)

theorem actualPalmTimeGridIso (s:Finset ℝ) (hs:s.Nonempty) (i:Fin (actualPalmTimeSize s+1)):
    actualPalmTimeGrid s hs i=(actualPalmTimeIso s hs i).val:=rfl

def actualPalmTimeSetEmbedding (s S:Finset ℝ) (hs:s.Nonempty) (hS:S.Nonempty) (h:s⊆S):
    Fin (actualPalmTimeSize s+1)↪o Fin (actualPalmTimeSize S+1):=
  OrderEmbedding.ofStrictMono
    (fun i=>(actualPalmTimeIso S hS).symm ⟨actualPalmTimeGrid s hs i,h (Finset.orderEmbOfFin_mem _ _ _)⟩)
    (by
      intro i j hij
      apply (actualPalmTimeIso S hS).symm.strictMono
      exact (actualPalmTimeGrid s hs).strictMono hij)

theorem actualPalmTimeSetEmbeddingExact (s S:Finset ℝ) (hs:s.Nonempty) (hS:S.Nonempty) (h:s⊆S)
    (i:Fin (actualPalmTimeSize s+1)):
    actualPalmTimeGrid S hS (actualPalmTimeSetEmbedding s S hs hS h i)=actualPalmTimeGrid s hs i:=by
  rw [actualPalmTimeGridIso]
  change ((actualPalmTimeIso S hS) ((actualPalmTimeIso S hS).symm ⟨actualPalmTimeGrid s hs i,_⟩)).val=_
  rw [OrderIso.apply_symm_apply]

def actualPalmTimeSetLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s:Finset ℝ) (hs:s.Nonempty):Measure (Fin (actualPalmTimeSize s+1)→ActualPalmConfig):=
  actualPalmFiniteGridLaw ρ hρ hρ1 p hp (actualPalmTimeSize s) (actualPalmTimeGrid s hs) (actualPalmTimeGrid s hs).monotone

theorem actualPalmTimeSetLawProbability (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s:Finset ℝ) (hs:s.Nonempty):IsProbabilityMeasure (actualPalmTimeSetLaw ρ hρ hρ1 p hp s hs):=
  actualPalmFiniteGridProbability ρ hρ hρ1 p hp _ _ _

theorem actualPalmTimeSetLawRestrict (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s S:Finset ℝ) (hs:s.Nonempty) (hS:S.Nonempty) (h:s⊆S):
    Measure.map (fun a:Fin (actualPalmTimeSize S+1)→ActualPalmConfig=>a∘actualPalmTimeSetEmbedding s S hs hS h)
      (actualPalmTimeSetLaw ρ hρ hρ1 p hp S hS)=actualPalmTimeSetLaw ρ hρ hρ1 p hp s hs:=by
  unfold actualPalmTimeSetLaw
  rw [actualPalmGridRestrict]
  congr 1
  funext i
  exact actualPalmTimeSetEmbeddingExact s S hs hS h i

#print axioms actualPalmTimeCard
#print axioms actualPalmTimeGridIso
#print axioms actualPalmTimeSetEmbeddingExact
#print axioms actualPalmTimeSetLawProbability
#print axioms actualPalmTimeSetLawRestrict
end
end ASEPTwoPin
