import RubinsteinDukeUniformRankStart

open Finset
namespace RubinsteinDuke

/-- Left current of one native attempt, including inactive reservoir clocks. -/
def rdAttemptLeftIncrement {n:ℕ}(S:Finset (Fin (n+1))) : RDAttempt n → ℤ
 | Sum.inl _ => 0
 | Sum.inr j => if j=0 then (if (0:Fin (n+1))∈S then 0 else 1)
   else if j=1 then (if (0:Fin (n+1))∈S then -1 else 0) else 0

/-- Transport the unique marked occupied site, with permanent deletion.
The bulk swap is the identity on a mark during inactive attempts. -/
def rdAttemptMarkNext {n:ℕ}(S:Finset (Fin (n+1)))(m:Option (Fin (n+1))) :
    RDAttempt n → Option (Fin (n+1))
 | Sum.inl i => if activeEdge i.castSucc i.succ S then m.map (Equiv.swap i.castSucc i.succ) else m
 | Sum.inr j => if j=1 then (if m=some 0 then none else m)
   else if j=3 then (if m=some (Fin.last n) then none else m) else m

theorem rd_attempt_marked_event {n:ℕ}(S:Finset (Fin (n+1)))(m:Option (Fin (n+1)))
    (hm:∀ i,m=some i→i∈S)(a:RDAttempt n):
    RDMarkedEvent n S m (rdAttemptNext S a) (rdAttemptMarkNext S m a) (rdAttemptLeftIncrement S a):=by
  cases a with
  | inl i =>
    by_cases h:activeEdge i.castSucc i.succ S
    · simpa [rdAttemptNext,rdAttemptMarkNext,rdAttemptLeftIncrement,h] using RDMarkedEvent.bulk S m i h
    · have hs:S.map (Equiv.swap i.castSucc i.succ).toEmbedding=S:=by
        ext x
        simp only [Finset.mem_map,Equiv.toEmbedding_apply]
        have H : (∃ a∈S,Equiv.swap i.castSucc i.succ a=x) ↔ Equiv.swap i.castSucc i.succ x∈S:=by
          constructor
          · rintro ⟨a,ha,rfl⟩
            simpa using ha
          · intro hx
            exact ⟨_,hx,by simp⟩
        rw [H]
        by_cases hx:x=i.castSucc
        · subst x
          simp only [Equiv.swap_apply_left]
          simp only [activeEdge,not_or,not_and,not_not] at h
          tauto
        · by_cases hy:x=i.succ
          · subst x
            simp only [Equiv.swap_apply_right]
            simp only [activeEdge,not_or,not_and,not_not] at h
            tauto
          · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
      simpa [rdAttemptNext,rdAttemptMarkNext,rdAttemptLeftIncrement,h,hs] using RDMarkedEvent.idle S m
  | inr j =>
    fin_cases j
    · by_cases h:(0:Fin (n+1))∈S
      · simpa [rdAttemptNext,rdAttemptMarkNext,rdAttemptLeftIncrement,h,Finset.insert_eq_of_mem h] using RDMarkedEvent.idle S m
      · simpa [rdAttemptNext,rdAttemptMarkNext,rdAttemptLeftIncrement,h] using RDMarkedEvent.leftInsert S m h
    · by_cases h:(0:Fin (n+1))∈S
      · simpa [rdAttemptNext,rdAttemptMarkNext,rdAttemptLeftIncrement,h] using RDMarkedEvent.leftErase S m h
      · have hn:m≠some (0:Fin (n+1)):=fun he=>h (hm 0 he)
        simpa [rdAttemptNext,rdAttemptMarkNext,rdAttemptLeftIncrement,h,hn,Finset.erase_eq_of_notMem h] using RDMarkedEvent.idle S m
    · by_cases h:Fin.last n∈S
      · simpa [rdAttemptNext,rdAttemptMarkNext,rdAttemptLeftIncrement,h,Finset.insert_eq_of_mem h] using RDMarkedEvent.idle S m
      · simpa [rdAttemptNext,rdAttemptMarkNext,rdAttemptLeftIncrement,h] using RDMarkedEvent.rightInsert S m h
    · by_cases h:Fin.last n∈S
      · simpa [rdAttemptNext,rdAttemptMarkNext,rdAttemptLeftIncrement,h] using RDMarkedEvent.rightErase S m h
      · have hn:m≠some (Fin.last n):=fun he=>h (hm _ he)
        simpa [rdAttemptNext,rdAttemptMarkNext,rdAttemptLeftIncrement,h,hn,Finset.erase_eq_of_notMem h] using RDMarkedEvent.idle S m

theorem rd_attempt_mark_next_valid {n:ℕ}(S:Finset (Fin (n+1)))(m:Option (Fin (n+1)))
    (hm:∀ i,m=some i→i∈S)(a:RDAttempt n):∀ i,rdAttemptMarkNext S m a=some i→i∈rdAttemptNext S a:=by
  have H:=rd_attempt_marked_event S m hm a
  cases m with
  | none =>
    have he:=rd_event_none_absorbing H
    simp [he]
  | some q =>
    intro i hi
    exact ((rd_event_rank_or_kill H (hm q rfl)).1 i hi).1

#print axioms rd_attempt_marked_event
#print axioms rd_attempt_mark_next_valid
end RubinsteinDuke
