import RubinsteinDukeMarkedRank

open Finset
namespace RubinsteinDuke

/-- One native occupancy event with the corresponding actual distinguished particle
update (none after its deletion), and the increment of left current. -/
inductive RDMarkedEvent (n : ℕ) :
    Finset (Fin (n+1)) → Option (Fin (n+1)) →
    Finset (Fin (n+1)) → Option (Fin (n+1)) → ℤ → Prop where
  | idle (S m) : RDMarkedEvent n S m S m 0
  | bulk (S m) (i : Fin n) (h : activeEdge i.castSucc i.succ S) :
      RDMarkedEvent n S m (S.map (Equiv.swap i.castSucc i.succ).toEmbedding)
        (m.map (Equiv.swap i.castSucc i.succ)) 0
  | leftInsert (S m) (h : (0:Fin (n+1))∉S) : RDMarkedEvent n S m (insert 0 S) m 1
  | rightInsert (S m) (h : Fin.last n∉S) : RDMarkedEvent n S m (insert (Fin.last n) S) m 0
  | leftErase (S m) (h : (0:Fin (n+1))∈S) :
      RDMarkedEvent n S m (S.erase 0) (if m=some 0 then none else m) (-1)
  | rightErase (S m) (h : Fin.last n∈S) :
      RDMarkedEvent n S m (S.erase (Fin.last n))
        (if m=some (Fin.last n) then none else m) 0

theorem rd_event_none_absorbing {n : ℕ} {S T : Finset (Fin (n+1))} {m : Option (Fin (n+1))}
    {δ : ℤ} (h : RDMarkedEvent n S none T m δ) : m=none := by
  cases h <;> simp

theorem rd_event_rank_or_kill {n : ℕ} {S T : Finset (Fin (n+1))}
    {r : Fin (n+1)} {m : Option (Fin (n+1))} {δ : ℤ}
    (h : RDMarkedEvent n S (some r) T m δ) (hr : r∈S) :
    (∀ q, m=some q → q∈T ∧ (actualRank T q:ℤ) = (actualRank S r:ℤ)+δ) ∧
    (m=none → ¬ (1 ≤ (actualRank S r:ℤ)+δ ∧ (actualRank S r:ℤ)+δ ≤ (T.card:ℤ))) := by
  cases h with
  | idle =>
    constructor
    · intro q hq
      cases hq
      exact ⟨hr,by simp⟩
    · simp
  | bulk i he =>
    constructor
    · intro q hq
      simp only [Option.map_some,Option.some.injEq] at hq
      subst q
      refine ⟨Finset.mem_map.mpr ⟨r,hr,rfl⟩,?_⟩
      rw [actualRank_bulk_swap n i S he r hr]
      simp
    · simp
  | leftInsert h0 =>
    constructor
    · intro q hq
      cases hq
      refine ⟨Finset.mem_insert_of_mem hr,?_⟩
      rw [actualRank_left_insert S r hr h0]
      push_cast
      simp
    · simp
  | rightInsert h0 =>
    constructor
    · intro q hq
      cases hq
      exact ⟨Finset.mem_insert_of_mem hr,by rw [actualRank_right_insert]; simp⟩
    · simp
  | leftErase h0 =>
    by_cases he : r=0
    · subst r
      constructor
      · intro q hq
        simp at hq
      · intro _
        rw [actualRank_left_kill]
        omega
    · have ht : (if some r=some (0:Fin (n+1)) then none else some r) = some r := by simp [he]
      rw [ht]
      constructor
      · intro q hq
        cases hq
        refine ⟨Finset.mem_erase.mpr ⟨he,hr⟩,?_⟩
        have hh := actualRank_left_erase S r hr h0 he
        omega
      · simp
  | rightErase h0 =>
    by_cases he : r=Fin.last n
    · subst r
      constructor
      · intro q hq
        simp at hq
      · intro _
        rw [actualRank_right_kill S h0,Finset.card_erase_of_mem h0]
        have hp := Finset.card_pos.mpr ⟨Fin.last n,h0⟩
        omega
    · have ht : (if some r=some (Fin.last n) then none else some r) = some r := by simp [he]
      rw [ht]
      constructor
      · intro q hq
        cases hq
        exact ⟨Finset.mem_erase.mpr ⟨he,hr⟩,by rw [actualRank_right_erase S r h0]; simp⟩
      · simp

/-- Finite attempt histories, with both null and active events; J is actual accumulated
left-reservoir current. The mark, once deleted, is never re-created. -/
inductive RDMarkedTrace (n : ℕ) (S : Finset (Fin (n+1))) (m : Option (Fin (n+1))) :
    Finset (Fin (n+1)) → Option (Fin (n+1)) → ℤ → Prop where
  | empty : RDMarkedTrace n S m S m 0
  | append {T U q q' J δ} : RDMarkedTrace n S m T q J →
      RDMarkedEvent n T q U q' δ → RDMarkedTrace n S m U q' (J+δ)

theorem rd_trace_alive_rank {n : ℕ} {S T : Finset (Fin (n+1))} {r q : Fin (n+1)} {J : ℤ}
    (h : RDMarkedTrace n S (some r) T (some q) J) (hr : r∈S) :
      q∈T ∧ (actualRank T q:ℤ) = (actualRank S r:ℤ)+J := by
  generalize hm : some q = m at h
  induction h generalizing q with
  | empty =>
    cases hm
    exact ⟨hr,by simp⟩
  | @append T U a b J δ ht hs ih =>
    cases a with
    | none =>
      have hnone := rd_event_none_absorbing hs
      rw [← hm] at hnone
      contradiction
    | some p =>
      obtain ⟨hp,hpRank⟩ := ih (q:=p) rfl
      obtain ⟨hAlive,_⟩ := rd_event_rank_or_kill hs hp
      obtain ⟨hq,hqRank⟩ := hAlive q hm.symm
      exact ⟨hq,by omega⟩

theorem rd_trace_alive_formal_rank_valid {n : ℕ} {S T : Finset (Fin (n+1))}
    {r q : Fin (n+1)} {J : ℤ} (hr : r∈S)
    (h : RDMarkedTrace n S (some r) T (some q) J) :
    1 ≤ (actualRank S r:ℤ)+J ∧ (actualRank S r:ℤ)+J ≤ (T.card:ℤ) := by
  obtain ⟨hq,hEq⟩ := rd_trace_alive_rank h hr
  obtain ⟨hlo,hhi⟩ := actualRank_valid T q hq
  omega

/-- At the first deletion event, the same formal rank leaves the allowed interval.
All preceding live trace prefixes stay in that interval by the preceding theorem. -/
theorem rd_trace_first_kill_exits {n : ℕ} {S T U : Finset (Fin (n+1))}
    {r q : Fin (n+1)} {J δ : ℤ} (hr : r∈S)
    (ht : RDMarkedTrace n S (some r) T (some q) J)
    (hs : RDMarkedEvent n T (some q) U none δ) :
    ¬ (1 ≤ (actualRank S r:ℤ)+(J+δ) ∧ (actualRank S r:ℤ)+(J+δ) ≤ (U.card:ℤ)) := by
  obtain ⟨hq,hEq⟩ := rd_trace_alive_rank ht hr
  obtain ⟨_,hKill⟩ := rd_event_rank_or_kill hs hq
  have hh := hKill rfl
  omega

end RubinsteinDuke

#print axioms RubinsteinDuke.rd_event_rank_or_kill
#print axioms RubinsteinDuke.rd_trace_alive_rank
#print axioms RubinsteinDuke.rd_trace_alive_formal_rank_valid
#print axioms RubinsteinDuke.rd_trace_first_kill_exits
