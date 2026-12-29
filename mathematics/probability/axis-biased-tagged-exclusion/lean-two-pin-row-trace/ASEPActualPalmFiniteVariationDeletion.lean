import ASEPActualPalmFinitePathVariation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualBoolFiniteVariationDelete (n:ℕ) (a:Fin (n+2)→Bool) (k:Fin (n+2)):
    actualBoolFiniteVariation n (a∘k.succAbove)≤actualBoolFiniteVariation (n+1) a:=by
  induction n with
  | zero=>exact zero_le _
  | succ n ih=>
    induction k using Fin.lastCases with
    | last=>
      have h: a∘(Fin.last (n+2)).succAbove=Fin.init a:=by funext i;rw [Function.comp_apply,Fin.succAbove_last];rfl
      rw [h]
      exact le_self_add
    | cast k=>
      induction k using Fin.lastCases with
      | last=>
        let κ:Fin (n+3):=(Fin.last (n+1)).castSucc
        let a':Fin (n+2)→Bool:=a∘κ.succAbove
        have hp:Fin.init a'=Fin.init (Fin.init a):=by
          funext i
          change a (κ.succAbove i.castSucc)=a i.castSucc.castSucc
          rw [Fin.succAbove_of_castSucc_lt _ _ (by unfold κ;change i.val<n+1;exact i.2)]
        have hl:a' (Fin.last (n+1))=a (Fin.last (n+2)):=by
          unfold a' Function.comp
          rw [Fin.succAbove_of_le_castSucc _ _ (le_refl _)];rfl
        have hv:a' ((Fin.last n).castSucc)=a ((Fin.last n).castSucc.castSucc):=by
          unfold a' Function.comp
          rw [Fin.succAbove_of_castSucc_lt _ _ (by exact_mod_cast Fin.castSucc_lt_last (Fin.last n))]
        change actualBoolFiniteVariation (n+1) a'≤_
        rw [actualBoolFiniteVariation,hp,hl,hv]
        change _≤actualBoolFiniteVariation n (Fin.init (Fin.init a))+
          actualBoolFlip (a ((Fin.last n).castSucc.castSucc)) (a ((Fin.last (n+1)).castSucc))+
          actualBoolFlip (a ((Fin.last (n+1)).castSucc)) (a (Fin.last (n+2)))
        have hT:=actualBoolFlipTriangle (a ((Fin.last n).castSucc.castSucc)) (a ((Fin.last (n+1)).castSucc)) (a (Fin.last (n+2)))
        exact (add_le_add_left hT (actualBoolFiniteVariation n (Fin.init (Fin.init a)))).trans_eq
          (add_assoc _ _ _).symm
      | cast k=>
        let κ:Fin (n+3):=k.castSucc.castSucc
        let a':Fin (n+2)→Bool:=a∘κ.succAbove
        have hp:Fin.init a'=(Fin.init a)∘k.castSucc.succAbove:=by
          funext i
          change a (κ.succAbove i.castSucc)=a ((k.castSucc.succAbove i).castSucc)
          congr 1
          by_cases h:i.castSucc<k.castSucc
          · rw [Fin.succAbove_of_castSucc_lt _ _ (by unfold κ;exact_mod_cast h),Fin.succAbove_of_castSucc_lt _ _ h]
          · rw [Fin.succAbove_of_le_castSucc _ _ (by unfold κ;exact_mod_cast le_of_not_gt h),Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
            rfl
        have hl:a' (Fin.last (n+1))=a (Fin.last (n+2)):=by unfold a' Function.comp;rw [Fin.succAbove_of_le_castSucc _ _ (by exact_mod_cast Fin.le_last k.castSucc)];rfl
        have hv:a' ((Fin.last n).castSucc)=a ((Fin.last (n+1)).castSucc):=by
          unfold a' Function.comp
          rw [Fin.succAbove_of_le_castSucc _ _ (by exact_mod_cast Fin.le_last k)];rfl
        change actualBoolFiniteVariation (n+1) a'≤_
        rw [actualBoolFiniteVariation,hp,hl,hv]
        exact add_le_add_right (ih (Fin.init a) k.castSucc) _

theorem actualBoolFiniteVariationRestrict (m n:ℕ) (a:Fin (n+1)→Bool) (e:Fin (m+1)↪o Fin (n+1)):
    actualBoolFiniteVariation m (a∘e)≤actualBoolFiniteVariation n a:=by
  induction n with
  | zero=>
    have H:=Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_fin] at H
    have he:m=0:=by omega
    subst m
    rfl
  | succ n ih=>
    have H:=Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_fin] at H
    by_cases hn:m=n+1
    · subst m
      have he:=actualFinOrderEmbeddingSelf e
      have hf:a∘e=a:=by funext i;exact congrArg a (he i)
      rw [hf]
    · obtain ⟨k,f,hf⟩:=actualFinOrderEmbeddingFactor e (by omega)
      have hh:a∘e=(a∘k.succAbove)∘f:=by funext i;exact congrArg a (hf i).symm
      rw [hh]
      exact (ih (a∘k.succAbove) f).trans (actualBoolFiniteVariationDelete n a k)

#print axioms actualBoolFiniteVariationDelete
#print axioms actualBoolFiniteVariationRestrict
end
end ASEPTwoPin
