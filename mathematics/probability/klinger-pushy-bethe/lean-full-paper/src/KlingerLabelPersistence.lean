import KlingerRayEnergy

noncomputable section
namespace PushyBethe
variable {b k : ℕ}
namespace LabeledMachine

theorem finish_label (hb : 0<b) (r : LocalRoute b k) (S : SearchState b k)
    (L : LabelLedger) (he : L.live=S.tokens) : (finish hb r S L he).ledger.label=L.label := by
  unfold finish; split_ifs <;> rfl

theorem finish_parent (hb : 0<b) (r : LocalRoute b k) (S : SearchState b k)
    (L : LabelLedger) (he : L.live=S.tokens) (h:S.tokens.Nonempty) :
    (finish hb r S L he).ledger.parent=L.label (r.terminal (S.eligibleChoice h) (S.available (S.eligibleChoice h))) := by
  unfold finish; rw [dif_pos h]; rfl

theorem finish_index (hb : 0<b) (r : LocalRoute b k) (S : SearchState b k)
    (L : LabelLedger) (he : L.live=S.tokens) (h:S.tokens.Nonempty) :
    (finish hb r S L he).ledger.index=0 := by
  unfold finish; rw [dif_pos h]; rfl

theorem step_label (hb : 0<b) (r : LocalRoute b k) (S : LabeledMachine b k) (bit : Bool) :
    (step hb r S bit).ledger.label =
      match S.machine with
      | .stopped _ _ => S.ledger.label
      | .reading R =>
        if bit then Function.update S.ledger.label R.nextAddress S.ledger.nextLabel else S.ledger.label := by
  rcases S with ⟨M,L,h⟩
  cases M with
  | stopped V n => rfl
  | reading R =>
    by_cases hr:R.rest.Nonempty
    · simp only [step,dif_pos hr]
      rfl
    · simp only [step,dif_neg hr]
      change (finish hb r (R.completedState bit) (L.read _ _ bit) (read_complete_live R L h bit)).ledger.label=_; rw [finish_label]; rfl

theorem step_label_stable (hb : 0<b) (r : LocalRoute b k) (S : LabeledMachine b k) (bit : Bool)
    (a : Address) (ha : Sum.inl a∈S.machine.seen) :
    (step hb r S bit).ledger.label a=S.ledger.label a := by
  rw [step_label]
  cases h:S.machine with
  | stopped _ _ => rfl
  | reading R =>
    have hne : a≠R.nextAddress := by
      intro he
      rw [he,h] at ha
      exact (VacancyMachine.next_not_seen (.reading R)) ha
    cases bit <;> simp [hne]

theorem step_label_read (hb : 0<b) (r : LocalRoute b k) (S : LabeledMachine b k)
    {R : ReadBlock b k} (hR : S.machine=.reading R) :
    (step hb r S true).ledger.label R.nextAddress=S.ledger.nextLabel := by
  rw [step_label,hR]
  simp

def streamRun (hb : 0<b) (r : LocalRoute b k) (w : ℕ→Bool) (n : ℕ) : LabeledMachine b k :=
  afterHistory hb r (streamHistory w n)

theorem streamRun_succ (hb : 0<b) (r : LocalRoute b k) (w : ℕ→Bool) (n : ℕ) :
    streamRun hb r w (n+1)=step hb r (streamRun hb r w n) (w n) := by
  rw [streamRun,streamHistory_succ,afterHistory_append]
  rfl

theorem streamRun_machine (hb : 0<b) (r : LocalRoute b k) (w : ℕ→Bool) (n : ℕ) :
    (streamRun hb r w n).machine=VacancyMachine.fromStream hb r.toPolicy w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [streamRun_succ,step_machine,ih,VacancyMachine.fromStream]

theorem streamRun_seen_mono (hb : 0<b) (r : LocalRoute b k) (w : ℕ→Bool) {m n : ℕ} (h:m≤n) :
    (streamRun hb r w m).machine.seen⊆(streamRun hb r w n).machine.seen := by
  induction n with
  | zero =>
    have he:m=0:=by omega
    subst m; exact Set.Subset.rfl
  | succ n ih =>
    rcases lt_or_eq_of_le h with hlt|rfl
    · rw [streamRun_succ,step_machine,VacancyMachine.seen_step]
      exact (ih (by omega)).trans (Set.subset_insert _ _)
    · exact Set.Subset.rfl

theorem streamRun_label_stable (hb : 0<b) (r : LocalRoute b k) (w : ℕ→Bool)
    {m n : ℕ} (h:m≤n) (a : Address) (ha : Sum.inl a∈(streamRun hb r w m).machine.seen) :
    (streamRun hb r w n).ledger.label a=(streamRun hb r w m).ledger.label a := by
  induction n with
  | zero =>
    have he:m=0:=by omega
    subst m; rfl
  | succ n ih =>
    rcases lt_or_eq_of_le h with hlt|rfl
    · rw [streamRun_succ,step_label_stable hb r _ _ a (streamRun_seen_mono hb r w (by omega : m≤n) ha)]
      exact ih (by omega)
    · rfl

#print axioms streamRun_label_stable
#print axioms streamRun_machine
end LabeledMachine
end PushyBethe
