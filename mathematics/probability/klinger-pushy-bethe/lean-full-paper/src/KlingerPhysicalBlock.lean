import KlingerPhysicalRead

noncomputable section
namespace PushyBethe

variable {b k : ℕ}

def physicalAdvance (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (M : VacancyMachine b k) (n : ℕ) : VacancyMachine b k :=
  (readStep hb p ω)^[n] M

theorem physicalAdvance_zero (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (M : VacancyMachine b k) : physicalAdvance hb p ω M 0=M := rfl

theorem physicalAdvance_succ (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (M : VacancyMachine b k) (n : ℕ) :
    physicalAdvance hb p ω M (n+1)=physicalAdvance hb p ω (readStep hb p ω M) n := by
  simp [physicalAdvance,Function.iterate_succ_apply]

theorem physicalAdvance_add (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (M : VacancyMachine b k) (m n : ℕ) :
    physicalAdvance hb p ω M (m+n)=physicalAdvance hb p ω (physicalAdvance hb p ω M m) n := by
  rw [physicalAdvance,add_comm,Function.iterate_add_apply]
  rfl

theorem physicalMicro_eq_advance (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) :
    physicalMicro hb p ω n=physicalAdvance hb p ω (VacancyMachine.start b k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [physicalMicro,ih,physicalAdvance_add]
    rfl

def physicalBlockCommit (B : VacancyBlock b k) (ω : Address ⊕ ℕ→Bool) : SearchState b k :=
  B.commit (B.sites.filter (fun a=>ω (Sum.inl a)=true)) (Finset.filter_subset _ _)

theorem readBlock_complete_after (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (R : ReadBlock b k) (hR : R.agrees (fun a=>ω (Sum.inl a))) :
    physicalAdvance hb p ω (.reading R) R.remaining.card =
      VacancyMachine.finish hb p (physicalBlockCommit R.plan ω) := by
  have general (n : ℕ) : ∀ R : ReadBlock b k,
      R.remaining.card=n → R.agrees (fun a=>ω (Sum.inl a)) →
      physicalAdvance hb p ω (.reading R) n =
        VacancyMachine.finish hb p (physicalBlockCommit R.plan ω) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro R hcard hag
      have hn : 0<n := by rw [←hcard]; exact Finset.card_pos.mpr R.pending
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      rw [physicalAdvance_succ]
      simp only [readStep,VacancyMachine.next,VacancyMachine.step]
      by_cases hr : R.rest.Nonempty
      · rw [dif_pos hr]
        have hc : (R.ongoing (ω (Sum.inl R.nextAddress)) hr).remaining.card=m := by
          change R.rest.card=m
          rw [R.rest_card,hcard]; omega
        exact ih m (by omega) _ hc (R.ongoing_agrees _ hag hr)
      · rw [dif_neg hr]
        have hz : R.rest=∅ := Finset.not_nonempty_iff_eq_empty.mp hr
        have hc:=R.rest_card
        rw [hz,Finset.card_empty,hcard] at hc
        have hm : m=0 := by omega
        rw [hm,physicalAdvance_zero,R.completedState_physical _ hag hz]
        rfl
  exact general _ R rfl hR

theorem block_complete_after (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (B : VacancyBlock b k) :
    physicalAdvance hb p ω (.reading (ReadBlock.start B)) B.sites.card =
      VacancyMachine.finish hb p (physicalBlockCommit B ω) :=
  readBlock_complete_after hb p ω _ (ReadBlock.start_agrees _ _)

def physicalSearchRun (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool) :
    ℕ → SearchState b k
  | 0 => physicalBlockCommit (initialBlock b k) ω
  | n+1 =>
    let S := physicalSearchRun hb p ω n
    if h:S.tokens.Nonempty then physicalBlockCommit (S.nextBlock hb p h) ω
    else S

theorem physicalSearchRun_step (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) (h : (physicalSearchRun hb p ω n).tokens.Nonempty) :
    physicalSearchRun hb p ω (n+1)=physicalBlockCommit ((physicalSearchRun hb p ω n).nextBlock hb p h) ω := by
  simp [physicalSearchRun,h]

#print axioms readBlock_complete_after
#print axioms block_complete_after
#print axioms physicalSearchRun_step
end PushyBethe
