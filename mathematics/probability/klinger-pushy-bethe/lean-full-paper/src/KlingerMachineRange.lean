import KlingerExposedCard

noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace PushyBethe
namespace VacancyMachine
variable {b k : ℕ}

def physicalSeen : VacancyMachine b k → Finset Address
  | .reading R => R.actualSeen
  | .stopped S _ => S.geo.exposed

theorem physicalSeen_iff (M : VacancyMachine b k) (x : Address) :
    x∈M.physicalSeen ↔ Sum.inl x∈M.seen := by
  cases M <;> simp [physicalSeen,seen]

theorem start_physicalSeen (b k : ℕ) : (start b k).physicalSeen=∅ := by
  simp [start,physicalSeen,ReadBlock.start_seen,initialBlock]

theorem read_step_seen_card (hb : 0<b) (p : RoutePolicy b k)
    (M : VacancyMachine b k) (bit : Bool) (hl : M.live) :
    (step hb p M bit).physicalSeen.card=M.physicalSeen.card+1 := by
  cases M with
  | stopped S n => exact False.elim hl
  | reading R =>
    have he : (step hb p (.reading R) bit).physicalSeen=insert R.nextAddress R.actualSeen := by
      ext x
      rw [physicalSeen_iff,seen_step]
      simp [next,seen]
    rw [he,Finset.card_insert_of_notMem R.next_not_seen]
    rfl

theorem fromStream_seen_card_before_stop (hb : 0<b) (p : RoutePolicy b k)
    (w : ℕ → Bool) (n : ℕ) (h : ∀ j<n,(fromStream hb p w j).live) :
    (fromStream hb p w n).physicalSeen.card=n := by
  induction n with
  | zero => simp [fromStream,start_physicalSeen]
  | succ n ih =>
    have hh:=ih (fun j hj=>h j (by omega))
    rw [fromStream,read_step_seen_card hb p _ _ (h n (by omega)),hh]

def terminalState : VacancyMachine b k → Option (SearchState b k)
  | .reading _ => none
  | .stopped S _ => some S

theorem terminalState_of_not_live (M : VacancyMachine b k) (h : ¬M.live) :
    ∃ S : SearchState b k, M.terminalState=some S ∧ M.physicalSeen=S.geo.exposed ∧
       (M.wellFormed → S.tokens=∅) ∧ (M.nonrootVisited → S.geo.NonrootVisited) := by
  cases M with
  | reading R => exact False.elim (h trivial)
  | stopped S n => exact ⟨S,rfl,rfl,id,id⟩

theorem firstStop_terminal_count (hb : 0<b) (p : RoutePolicy b k)
    (w : ℕ → Bool) (N : ℕ) (h : w∈machineFirstStop hb p N) :
    ∃ S : SearchState b k, (fromStream hb p w N).terminalState=some S ∧
      S.tokens=∅ ∧ N=initialCount b k+b^(k+1)*S.geo.visited.card := by
  have hh := fromStream_seen_card_before_stop hb p w N h.2
  obtain ⟨S,hS,hseen,ht,hv⟩ := terminalState_of_not_live _ h.1
  refine ⟨S,hS,ht (fromStream_wellFormed hb p w N),?_⟩
  rw [hseen,S.geo.exposed_card (hv (fromStream_nonroot hb p w N))] at hh
  exact hh.symm

theorem firstStop_exact_count (hb : 0<b) (p : RoutePolicy b k)
    (w : ℕ → Bool) (m : ℕ) (h : w∈machineFirstStop hb p (initialCount b k+b^(k+1)*m)) :
    ∃ S : SearchState b k,
      (fromStream hb p w (initialCount b k+b^(k+1)*m)).terminalState=some S ∧
      S.tokens=∅ ∧ S.geo.visited.card=m := by
  obtain ⟨S,hS,ht,he⟩ := firstStop_terminal_count hb p w _ h
  refine ⟨S,hS,ht,?_⟩
  have hD : 0<b^(k+1) := by positivity
  have hh : b^(k+1)*m=b^(k+1)*S.geo.visited.card := by omega
  exact (Nat.eq_of_mul_eq_mul_left hD hh).symm

end VacancyMachine

#print axioms VacancyMachine.read_step_seen_card
#print axioms VacancyMachine.fromStream_seen_card_before_stop
#print axioms VacancyMachine.firstStop_terminal_count
#print axioms VacancyMachine.firstStop_exact_count
end PushyBethe
