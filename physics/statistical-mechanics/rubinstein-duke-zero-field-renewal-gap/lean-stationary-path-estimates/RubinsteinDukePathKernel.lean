import RubinsteinDukeRankWindow
open Finset
open scoped BigOperators
namespace RubinsteinDuke

noncomputable def rdOptionMarkTest {n:ℕ}(f:RDOneMark n→ℝ)(S:Finset (Fin (n+1))):
    Option (Fin (n+1))→ℝ
 | none=>0
 | some r=>if h:r∈S then f (rdOccMarkToOne n ⟨S,⟨r,h⟩⟩) else 0

theorem rd_attempt_mark_value_exact {n:ℕ}(f:RDOneMark n→ℝ)(S:Finset (Fin (n+1)))
    (r:Fin (n+1))(hr:r∈S)(a:RDAttempt n):
    rdOptionMarkTest f (rdAttemptNext S a) (rdAttemptMarkNext S (some r) a)=
      rdMarkedAttemptValue f (rdOccMarkToOne n ⟨S,⟨r,hr⟩⟩) a:=by
  have E:=rd_attempt_mark_next_valid S (some r) (by intro i hi; simp at hi; simpa [←hi] using hr) a
  cases a with
  | inl i=>
    by_cases h:activeEdge i.castSucc i.succ S
    · have hi:(Equiv.swap i.castSucc i.succ r)∈S.map (Equiv.swap i.castSucc i.succ).toEmbedding:=mem_map.mpr ⟨r,hr,rfl⟩
      simp only [rdAttemptMarkNext,h,if_true,Option.map_some,rdAttemptNext,rdOptionMarkTest,hi,dif_pos,
        rdMarkedAttemptValue,rdOccMarkToOne,edgeMarkEquiv,markPerm]
      simp [h]
    · have H:=rd_attempt_marked_event S (some r) (by intro i hi; simp at hi; simpa [←hi] using hr) (Sum.inl i)
      have hs:S.map (Equiv.swap i.castSucc i.succ).toEmbedding=S:=by
        ext x
        simp only [mem_map,Equiv.toEmbedding_apply]
        have he : (∃ a∈S,Equiv.swap i.castSucc i.succ a=x) ↔ Equiv.swap i.castSucc i.succ x∈S:=by
          constructor
          · rintro ⟨a,ha,rfl⟩;simpa using ha
          · intro hx;exact ⟨_,hx,by simp⟩
        rw [he]
        by_cases hx:x=i.castSucc
        · subst x;simp only [Equiv.swap_apply_left];simp only [activeEdge,not_or,not_and,not_not] at h;tauto
        · by_cases hy:x=i.succ
          · subst x;simp only [Equiv.swap_apply_right];simp only [activeEdge,not_or,not_and,not_not] at h;tauto
          · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
      simp [rdAttemptMarkNext,rdAttemptNext,rdOptionMarkTest,rdMarkedAttemptValue,rdOccMarkToOne,h,hs,hr]
  | inr j=>
    fin_cases j <;>
      simp only [rdAttemptMarkNext,rdAttemptNext,rdMarkedAttemptValue,rdMarkedBirth,rdMarkedDeath,rdOccMarkToOne,
        rdOptionMarkTest,endMarkEquiv,endToggle]
    · by_cases h:(0:Fin (n+1))∈S
      · simp [h,hr,Finset.insert_eq_of_mem h]
      · have hn:(0:Fin (n+1))≠r:=fun he=>h (he ▸ hr)
        simp [endToggle,h,hn,hr,mem_insert_of_mem hr]
    · by_cases h:r=(0:Fin (n+1))
      · subst r;simp
      · by_cases hs:(0:Fin (n+1))∈S
        · simp [endToggle,h,Ne.symm h,hs,hr]
        · simp [endToggle,h,Ne.symm h,hs,hr,Finset.erase_eq_of_notMem hs]
    · by_cases h:Fin.last n∈S
      · simp [h,hr,Finset.insert_eq_of_mem h]
      · have hn:Fin.last n≠r:=fun he=>h (he ▸ hr)
        simp [endToggle,h,hn,hr,mem_insert_of_mem hr]
    · by_cases h:r=Fin.last n
      · subst r;simp
      · by_cases hs:Fin.last n∈S
        · simp [endToggle,h,Ne.symm h,hs,hr]
        · simp [endToggle,h,Ne.symm h,hs,hr,Finset.erase_eq_of_notMem hs]

#print axioms rd_attempt_mark_value_exact
end RubinsteinDuke
