import KlingerLabeledMachine

noncomputable section
namespace PushyBethe
variable {b k : ℕ}
namespace LabeledMachine

def next (S : LabeledMachine b k) : Address ⊕ ℕ :=
  match S.machine with
  | .reading _ => Sum.inl S.ledger.nextLabel
  | .stopped _ n => Sum.inr n

def seen (S : LabeledMachine b k) : Set (Address ⊕ ℕ) :=
  Sum.inl '' (S.ledger.seen : Set Address) ∪
    (match S.machine with
      | .reading _ => ∅
      | .stopped _ n => Sum.inr '' {i : ℕ | i<n})

theorem next_not_seen (S : LabeledMachine b k) : S.next∉S.seen := by
  rcases S with ⟨M,L,h⟩
  cases M with
  | reading R => simpa [next,seen] using L.nextFresh
  | stopped V n => simp [next,seen]

theorem finish_ledger_seen (hb : 0<b) (r : LocalRoute b k) (S : SearchState b k) (L : LabelLedger)
    (he : L.live=S.tokens) : (finish hb r S L he).ledger.seen=L.seen := by
  classical
  unfold finish
  split_ifs <;> rfl

theorem finish_seen (hb : 0<b) (r : LocalRoute b k) (S : SearchState b k) (L : LabelLedger)
    (he : L.live=S.tokens) : (finish hb r S L he).seen=Sum.inl '' (L.seen : Set Address) := by
  unfold seen
  rw [finish_ledger_seen,finish_machine]
  unfold VacancyMachine.finish
  split_ifs <;> simp

theorem seen_step (hb : 0<b) (r : LocalRoute b k) (S : LabeledMachine b k) (bit : Bool) :
    (S.step hb r bit).seen=insert S.next S.seen := by
  rcases S with ⟨M,L,h⟩
  cases M with
  | stopped V n =>
    change (Sum.inl '' (L.seen : Set Address)) ∪ (Sum.inr '' {i : ℕ | i<n+1}) =
      insert (Sum.inr n) ((Sum.inl '' (L.seen : Set Address)) ∪ (Sum.inr '' {i : ℕ | i<n}))
    ext a
    cases a with
    | inl x => simp
    | inr i => simp; omega
  | reading R =>
    simp only [step,next,seen]
    split_ifs with hr
    · change (Sum.inl '' (↑(insert L.nextLabel L.seen) : Set Address)) ∪ ∅ =
        insert (Sum.inl L.nextLabel) (Sum.inl '' (L.seen : Set Address) ∪ ∅)
      ext a; simp; aesop
    · change (finish hb r (R.completedState bit) (L.read _ _ bit) (read_complete_live R L h bit)).seen =
        insert (Sum.inl L.nextLabel) (Sum.inl '' (L.seen : Set Address) ∪ ∅)
      rw [finish_seen]
      change Sum.inl '' (↑(insert L.nextLabel L.seen) : Set Address)=_
      ext a; simp; aesop

def afterHistory (hb : 0<b) (r : LocalRoute b k) (h : List Bool) : LabeledMachine b k :=
  h.foldl (step hb r) (start b k)

theorem afterHistory_append (hb : 0<b) (r : LocalRoute b k) (h : List Bool) (bit : Bool) :
    afterHistory hb r (h++[bit])=step hb r (afterHistory hb r h) bit := by
  simp [afterHistory,List.foldl_append]

theorem afterHistory_machine (hb : 0<b) (r : LocalRoute b k) (h : List Bool) :
    (afterHistory hb r h).machine=VacancyMachine.afterHistory hb r.toPolicy h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h bit ih =>
    rw [afterHistory_append,step_machine,ih,VacancyMachine.afterHistory_append]

theorem afterHistory_seen_mono (hb : 0<b) (r : LocalRoute b k) (h t : List Bool) :
    (afterHistory hb r h).seen⊆(afterHistory hb r (h++t)).seen := by
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t b ih =>
    rw [←List.append_assoc,afterHistory_append,seen_step]
    exact ih.trans (Set.subset_insert _ _)

theorem afterHistory_fresh (hb : 0<b) (r : LocalRoute b k) (h : List Bool)
    {i : ℕ} (hi : i<h.length) :
    (afterHistory hb r (h.take i)).next≠(afterHistory hb r h).next := by
  let a := h.take i
  let bit := h[i]
  let t := h.drop (i+1)
  have he : h=(a++[bit])++t := by
    dsimp [a,bit,t]
    rw [←List.take_succ_eq_append_getElem hi,List.take_append_drop]
  have h1 : (afterHistory hb r a).next∈(afterHistory hb r (a++[bit])).seen := by
    rw [afterHistory_append,seen_step]
    exact Set.mem_insert _ _
  have h2 := afterHistory_seen_mono hb r (a++[bit]) t h1
  rw [←he] at h2
  intro hEq
  exact (afterHistory hb r h).next_not_seen (hEq ▸ h2)

def exposure (hb : 0<b) (r : LocalRoute b k) : FreshExposure (Address ⊕ ℕ) where
  site h := (afterHistory hb r h).next
  fresh h i hi := afterHistory_fresh hb r h hi

#print axioms exposure
#print axioms afterHistory_machine
end LabeledMachine
end PushyBethe
