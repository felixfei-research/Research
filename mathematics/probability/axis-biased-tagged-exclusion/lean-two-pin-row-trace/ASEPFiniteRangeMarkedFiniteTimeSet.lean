import ASEPFiniteRangeMarkedGridEmbedding
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedTimeSetLaw (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (s:Finset NNReal) (hs:s.Nonempty):Measure (Fin (actualPalmMarkedTimeSize s+1)→(ASEPFiniteRangeMarkedState D)):=
  asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp (actualPalmMarkedTimeSize s) (actualPalmMarkedTimeGrid s hs) (actualPalmMarkedTimeGrid s hs).monotone

theorem asepFiniteRangeMarkedTimeSetLawProbability (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (s:Finset NNReal) (hs:s.Nonempty):IsProbabilityMeasure (asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp s hs):=
  asepFiniteRangeMarkedFiniteGridProbability D ρ hρ hρ1 p hp _ _ _

theorem asepFiniteRangeMarkedTimeSetLawRestrict (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (s S:Finset NNReal) (hs:s.Nonempty) (hS:S.Nonempty) (h:s⊆S):
    Measure.map (fun a:Fin (actualPalmMarkedTimeSize S+1)→(ASEPFiniteRangeMarkedState D)=>a∘actualPalmMarkedTimeSetEmbedding s S hs hS h)
      (asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp S hS)=asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp s hs:=by
  unfold asepFiniteRangeMarkedTimeSetLaw
  rw [asepFiniteRangeMarkedGridRestrict]
  congr 1
  funext i
  exact actualPalmMarkedTimeSetEmbeddingExact s S hs hS h i

#print axioms asepFiniteRangeMarkedTimeSetLawProbability
#print axioms asepFiniteRangeMarkedTimeSetLawRestrict
end
end ASEPTwoPin
