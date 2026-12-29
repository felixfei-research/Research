import ASEPActualPalmGridDeletion
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualFinOrderEmbeddingSelf {n:ℕ} (e:Fin n↪o Fin n) :
    ∀ i,e i=i:=by
  let E:Fin n ≃o Fin n:=
    { Equiv.ofBijective e ⟨e.injective,Finite.injective_iff_surjective.mp e.injective⟩ with
      map_rel_iff':=e.map_rel_iff }
  have h:E=OrderIso.refl _:=Subsingleton.elim _ _
  intro i
  exact congrArg (fun E:Fin n≃o Fin n=>E i) h

theorem actualFinOrderEmbeddingFactor {m n:ℕ} (e:Fin m↪o Fin (n+1)) (hm:m<n+1):
    ∃ k:Fin (n+1),∃ f:Fin m↪o Fin n, ∀ i,k.succAbove (f i)=e i:=by
  have hns:¬Function.Surjective e:=by
    intro hs
    have H:=Fintype.card_le_of_surjective e hs
    simp only [Fintype.card_fin] at H
    omega
  unfold Function.Surjective at hns
  push_neg at hns
  obtain ⟨k,hk⟩:=hns
  have H:∀ i,∃ j,k.succAbove j=e i:=fun i=>Fin.exists_succAbove_eq (hk i)
  choose f hf using H
  have hmono:StrictMono f:=by
    intro i j hij
    apply (Fin.succAboveOrderEmb k).lt_iff_lt.mp
    change k.succAbove (f i)<k.succAbove (f j)
    rw [hf,hf]
    exact e.strictMono hij
  exact ⟨k,OrderEmbedding.ofStrictMono f hmono,hf⟩

theorem actualPalmGridRestrict (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (m n:ℕ) (τ:Fin (n+1)→ℝ) (hτ:Monotone τ) (e:Fin (m+1)↪o Fin (n+1)):
    Measure.map (fun h:Fin (n+1)→ActualPalmConfig=>h∘e) (actualPalmFiniteGridLaw ρ hρ hρ1 p hp n τ hτ)=
      actualPalmFiniteGridLaw ρ hρ hρ1 p hp m (τ∘e) (hτ.comp e.monotone):=by
  induction n with
  | zero=>
    have H:=Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_fin] at H
    have he:m=0:=by omega
    subst m
    have he:=actualFinOrderEmbeddingSelf e
    have hf:(fun h:Fin 1→ActualPalmConfig=>h∘e)=id:=by funext h i;exact congrArg h (he i)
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
      have hf:(fun h:Fin (n+2)→ActualPalmConfig=>h∘e)=id:=by funext h i;exact congrArg h (he i)
      rw [hf,Measure.map_id]
      congr 1
      funext i
      exact congrArg τ (he i).symm
    · obtain ⟨k,f,hf⟩:=actualFinOrderEmbeddingFactor e (by omega)
      have hmap:(fun h:Fin (n+2)→ActualPalmConfig=>h∘e) =
          (fun h:Fin (n+1)→ActualPalmConfig=>h∘f) ∘ actualPalmDropHistory n k:=by
        funext h i;exact congrArg h (hf i).symm
      have hmf:Measurable (fun h:Fin (n+1)→ActualPalmConfig=>h∘f):=measurable_pi_lambda _ (fun i=>measurable_pi_apply (f i))
      rw [hmap,←Measure.map_map hmf (actualPalmDropHistoryMeasurable n k)]
      rw [actualPalmGridDelete]
      rw [ih]
      congr 1
      funext i
      exact congrArg τ (hf i)

#print axioms actualFinOrderEmbeddingSelf
#print axioms actualFinOrderEmbeddingFactor
#print axioms actualPalmGridRestrict
end
end ASEPTwoPin
