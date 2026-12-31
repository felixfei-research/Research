import KlingerRaneyCount

noncomputable section
open scoped BigOperators
namespace PushyBethe

theorem raney_rev_prefix {L : ℕ} (b : Fin L → ℤ) {n : ℕ} (hn : n≤L) :
    raneyWordPrefix (fun j => b j.rev) n = raneyWordPrefix b L - raneyWordPrefix b (L-n) := by
  induction n with
  | zero => simp [raneyWordPrefix]
  | succ n ih =>
    have hn' : n<L := by omega
    have hsub : L-(n+1)<L := by omega
    have hsub' : L-(n+1)+1=L-n := by omega
    have hrev : (⟨n,hn'⟩ : Fin L).rev=⟨L-(n+1),hsub⟩ := by
      apply Fin.ext
      simp [Fin.rev]
    rw [raneyWordPrefix_succ _ hn',ih hn'.le,hrev]
    have he := raneyWordPrefix_succ b hsub
    rw [hsub'] at he
    linarith

def reverseVacancyWord {L m : ℕ} (w : VacancyWord L m) : VacancyWord L m := by
  refine ⟨fun j => w.val j.rev,?_⟩
  have hh := Equiv.sum_comp (Fin.revPerm : Fin L ≃ Fin L)
    (fun j : Fin L => if w.val j=true then (1:ℕ) else 0)
  rw [←Finset.sum_filter,←Finset.sum_filter] at hh
  simpa [w.property] using hh

theorem reverseVacancyWord_involutive {L m : ℕ} (w : VacancyWord L m) :
    reverseVacancyWord (reverseVacancyWord w)=w := by
  apply Subtype.ext
  funext j
  change w.val j.rev.rev=w.val j
  rw [Fin.rev_rev]

def queueAt {L m : ℕ} (D C : ℕ) (w : VacancyWord L m) (n : ℕ) : ℤ :=
  (C:ℤ)-raneyWordPrefix (fun j => vacancyNegInc D (w.val j)) n

def queueStops {L m : ℕ} (D C : ℕ) (w : VacancyWord L m) : Prop :=
  queueAt D C w L=0 ∧ ∀ n<L, 0<queueAt D C w n

theorem queueAt_full {L m D C : ℕ} (hL : L=C+D*m) (w : VacancyWord L m) :
    queueAt D C w L=0 := by
  unfold queueAt
  rw [raneyWordPrefix_full,vacancyNegInc_sum]
  have hh : (L:ℤ)=(C:ℤ)+(D:ℤ)*m := by exact_mod_cast hL
  linarith

theorem queue_reverse_good {L m D C : ℕ} [NeZero L] (hL : L=C+D*m)
    (w : VacancyWord L m) :
    queueStops D C w ↔ goodVacancyWord D (reverseVacancyWord w) := by
  have hsum : raneyWordPrefix (fun j => vacancyNegInc D (w.val j)) L=(C:ℤ) := by
    have hh := queueAt_full hL w
    unfold queueAt at hh
    omega
  have he (n : ℕ) (hn : n≤L) :
      raneyWordPrefix (fun j => vacancyNegInc D ((reverseVacancyWord w).val j)) n =
         queueAt D C w (L-n) := by
    have hh := raney_rev_prefix (fun j => vacancyNegInc D (w.val j)) hn
    rw [hsum] at hh
    exact hh
  constructor
  · intro h n hn hn'
    change 0<raneyWordPrefix (fun j => vacancyNegInc D ((reverseVacancyWord w).val j)) n
    rw [he n hn']
    exact h.2 _ (by omega)
  · intro h
    refine ⟨queueAt_full hL w,?_⟩
    intro n hn
    have hh := h (L-n) (by omega) (by omega)
    change 0<raneyWordPrefix (fun j => vacancyNegInc D ((reverseVacancyWord w).val j)) (L-n) at hh
    rw [he (L-n) (by omega),show L-(L-n)=n by omega] at hh
    exact hh

def queueGoodEquiv {L m D C : ℕ} [NeZero L] (hL : L=C+D*m) :
    {w : VacancyWord L m // queueStops D C w} ≃
      {w : VacancyWord L m // goodVacancyWord D w} where
  toFun w := ⟨reverseVacancyWord w.val,(queue_reverse_good hL w.val).mp w.property⟩
  invFun w := ⟨reverseVacancyWord w.val,(queue_reverse_good hL _).mpr (by
    rw [reverseVacancyWord_involutive]; exact w.property)⟩
  left_inv w := Subtype.ext (reverseVacancyWord_involutive w.val)
  right_inv w := Subtype.ext (reverseVacancyWord_involutive w.val)

theorem queue_word_count {L m D C : ℕ} [NeZero L] (hC : 0<C) (hL : L=C+D*m) :
    L*Nat.card {w : VacancyWord L m // queueStops D C w}=C*L.choose m := by
  rw [Nat.card_congr (queueGoodEquiv hL)]
  exact raney_word_count hC hL

#print axioms raney_rev_prefix
#print axioms queue_reverse_good
#print axioms queue_word_count
end PushyBethe
