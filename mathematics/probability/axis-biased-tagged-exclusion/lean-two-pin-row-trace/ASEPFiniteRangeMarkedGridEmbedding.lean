import ASEPActualPalmGridEmbedding
import ASEPFiniteRangeMarkedGridDeletion
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedGridRestrict (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (m n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:Monotone τ) (e:Fin (m+1)↪o Fin (n+1)):
    Measure.map (fun h:Fin (n+1)→(ASEPFiniteRangeMarkedState D)=>h∘e) (asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ)=
      asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp m (τ∘e) (hτ.comp e.monotone):=by
  induction n with
  | zero=>
    have H:=Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_fin] at H
    have he:m=0:=by omega
    subst m
    have he:=actualFinOrderEmbeddingSelf e
    have hf:(fun h:Fin 1→(ASEPFiniteRangeMarkedState D)=>h∘e)=id:=by funext h i;exact congrArg h (he i)
    rw [hf,Measure.map_id]
    congr 1
    funext i
    exact congrArg τ (he i).symm
  | succ n ih=>
    have H:=Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_fin] at H
    by_cases hn:m=n+1
    · subst m
      have he:=actualFinOrderEmbeddingSelf e
      have hf:(fun h:Fin (n+2)→(ASEPFiniteRangeMarkedState D)=>h∘e)=id:=by funext h i;exact congrArg h (he i)
      rw [hf,Measure.map_id]
      congr 1
      funext i
      exact congrArg τ (he i).symm
    · obtain ⟨k,f,hf⟩:=actualFinOrderEmbeddingFactor e (by omega)
      have hmap:(fun h:Fin (n+2)→(ASEPFiniteRangeMarkedState D)=>h∘e) =
          (fun h:Fin (n+1)→(ASEPFiniteRangeMarkedState D)=>h∘f) ∘ asepFiniteRangeMarkedDropHistory D n k:=by
        funext h i;exact congrArg h (hf i).symm
      have hmf:Measurable (fun h:Fin (n+1)→(ASEPFiniteRangeMarkedState D)=>h∘f):=measurable_pi_lambda _ (fun i=>measurable_pi_apply (f i))
      rw [hmap,←Measure.map_map hmf (asepFiniteRangeMarkedDropHistoryMeasurable D n k)]
      rw [asepFiniteRangeMarkedGridDelete]
      rw [ih]
      congr 1
      funext i
      exact congrArg τ (hf i)

#print axioms asepFiniteRangeMarkedGridRestrict
end
end ASEPTwoPin
