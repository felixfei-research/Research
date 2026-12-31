import KlingerVirtualReadBlock

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

def machineReadsAgree (ω : Address ⊕ ℕ→Bool) (M : VacancyMachine b k) : Prop :=
  match M with
  | .reading R => R.agrees (fun a=>ω (Sum.inl a))
  | .stopped _ _ => True

theorem physicalMicro_agrees (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool) (n : ℕ) :
    machineReadsAgree ω (physicalMicro hb p ω n) := by
  induction n with
  | zero => exact ReadBlock.start_agrees _ _
  | succ n ih =>
    rw [physicalMicro,readStep]
    cases he:physicalMicro hb p ω n with
    | stopped V j => trivial
    | reading R =>
      rw [he] at ih
      simp only [VacancyMachine.step,VacancyMachine.next]
      split_ifs with hr
      · exact R.ongoing_agrees _ ih hr
      · unfold VacancyMachine.finish
        split_ifs
        · exact ReadBlock.start_agrees _ _
        · trivial

theorem virtualBlock_complete (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (n : ℕ) (R : ReadBlock b k) (hR : (virtualRun hb r η n).machine=.reading R)
    (h : R.remaining.card>0)
    (hn : (physicalBlockCommit R.plan (virtualPhysicalField hb r η)).tokens.Nonempty) :
    let V := virtualRun hb r η (n+R.remaining.card)
    V.ledger.parent=V.ledger.label
      (r.terminal ((physicalBlockCommit R.plan (virtualPhysicalField hb r η)).eligibleChoice hn)
        ((physicalBlockCommit R.plan (virtualPhysicalField hb r η)).available
          ((physicalBlockCommit R.plan (virtualPhysicalField hb r η)).eligibleChoice hn))) ∧ V.ledger.index=0 := by
  let m := R.remaining.card-1
  have hm : m<R.remaining.card := by dsimp [m]; omega
  obtain ⟨R',hM,hPlan,hCard,_,_⟩:=virtualBlock_partial hb r η n R hR m hm
  have hr : ¬R'.rest.Nonempty := by
    rw [←Finset.card_pos,R'.rest_card,hCard]
    dsimp [m]; omega
  have hag := physicalMicro_agrees hb r.toPolicy (virtualPhysicalField hb r η) (n+m)
  rw [←virtualRun_machine hb r η,hM] at hag
  have hbit : η (virtualRun hb r η (n+m)).next=virtualPhysicalField hb r η (Sum.inl R'.nextAddress) := by
    rw [←virtualRun_actual_bit hb r η (n+m),hM]
    rfl
  have hcomplete : R'.completedState (η (virtualRun hb r η (n+m)).next)=
      physicalBlockCommit R.plan (virtualPhysicalField hb r η) := by
    rw [hbit,ReadBlock.completedState_physical _ _ hag (Finset.not_nonempty_iff_eq_empty.mp hr),hPlan]
    rfl
  have hn' : (R'.completedState (η (virtualRun hb r η (n+m)).next)).tokens.Nonempty := hcomplete.symm ▸ hn
  have hh := LabeledMachine.completed_step_parent hb r (virtualRun hb r η (n+m)) _ hM hr hn'
  have he : n+R.remaining.card=n+m+1 := by dsimp [m]; omega
  rw [he,virtualRun_succ]
  have congrParent {S T : SearchState b k} (he:S=T) (hS:S.tokens.Nonempty) (hT:T.tokens.Nonempty) :
      r.terminal (S.eligibleChoice hS) (S.available (S.eligibleChoice hS))=
      r.terminal (T.eligibleChoice hT) (T.available (T.eligibleChoice hT)) := by subst T; rfl
  simpa only [congrParent hcomplete hn' hn] using hh

#print axioms physicalMicro_agrees
#print axioms virtualBlock_complete
end PushyBethe
