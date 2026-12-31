import KlingerVirtualCoupling

noncomputable section
namespace PushyBethe
variable {b k : ℕ}
namespace LabeledMachine

theorem ongoing_step_data (hb : 0<b) (r : LocalRoute b k) (S : LabeledMachine b k)
    (bit : Bool) {R : ReadBlock b k} (hR:S.machine=.reading R) (hr:R.rest.Nonempty) :
    (step hb r S bit).machine=.reading (R.ongoing bit hr) ∧
    (step hb r S bit).ledger.parent=S.ledger.parent ∧
    (step hb r S bit).ledger.index=S.ledger.index+1 := by
  rcases S with ⟨M,L,h⟩
  change M=.reading R at hR
  subst M
  simp only [step,dif_pos hr]
  exact ⟨rfl,rfl,rfl⟩

theorem completed_step_parent (hb : 0<b) (r : LocalRoute b k) (S : LabeledMachine b k)
    (bit : Bool) {R : ReadBlock b k} (hR:S.machine=.reading R) (hr:¬R.rest.Nonempty)
    (hn : (R.completedState bit).tokens.Nonempty) :
    let S' := step hb r S bit
    S'.ledger.parent=S'.ledger.label (r.terminal ((R.completedState bit).eligibleChoice hn)
      ((R.completedState bit).available ((R.completedState bit).eligibleChoice hn))) ∧ S'.ledger.index=0 := by
  rcases S with ⟨M,L,h⟩
  change M=.reading R at hR
  subst M
  simp only [step,dif_neg hr]
  change (finish hb r (R.completedState bit) (L.read _ _ bit) (read_complete_live R L h bit)).ledger.parent =
    (finish hb r (R.completedState bit) (L.read _ _ bit) (read_complete_live R L h bit)).ledger.label _ ∧ _
  constructor
  · rw [finish_parent hb r _ _ _ hn,finish_label]
  · exact finish_index hb r _ _ (read_complete_live R L h bit) hn

end LabeledMachine

theorem virtualBlock_partial (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (n : ℕ) (R : ReadBlock b k) (hR:(virtualRun hb r η n).machine=.reading R)
    (i : ℕ) (hi:i<R.remaining.card) :
    ∃ R' : ReadBlock b k,
      (virtualRun hb r η (n+i)).machine=.reading R' ∧ R'.plan=R.plan ∧
      R'.remaining.card=R.remaining.card-i ∧
      (virtualRun hb r η (n+i)).ledger.parent=(virtualRun hb r η n).ledger.parent ∧
      (virtualRun hb r η (n+i)).ledger.index=(virtualRun hb r η n).ledger.index+i := by
  induction i with
  | zero => exact ⟨R,by simpa using hR,rfl,by simp,by simp,by simp⟩
  | succ i ih =>
    obtain ⟨R',hM,hPlan,hCard,hParent,hIndex⟩:=ih (by omega)
    have hr : R'.rest.Nonempty := Finset.card_pos.mp (by rw [R'.rest_card,hCard]; omega)
    let bit := η (virtualRun hb r η (n+i)).next
    have hh:=LabeledMachine.ongoing_step_data hb r (virtualRun hb r η (n+i)) bit hM hr
    rw [show n+(i+1)=n+i+1 by omega,virtualRun_succ] 
    refine ⟨R'.ongoing bit hr,hh.1,hPlan,?_,hh.2.1.trans hParent,?_⟩
    · change R'.rest.card=_
      rw [R'.rest_card,hCard]
      omega
    · rw [hh.2.2,hIndex]; omega

theorem virtualBlock_index (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (n : ℕ) (R : ReadBlock b k) (hR : (virtualRun hb r η n).machine=.reading R)
    (i : ℕ) (hi : i<R.remaining.card) :
    (virtualRun hb r η (n+i)).next =
      Sum.inl ((virtualRun hb r η n).ledger.parent++[(virtualRun hb r η n).ledger.index+i]) := by
  obtain ⟨R',hM,_,_,hP,hI⟩:=virtualBlock_partial hb r η n R hR i hi
  unfold LabeledMachine.next
  rw [hM]
  change Sum.inl ((virtualRun hb r η (n+i)).ledger.parent++[(virtualRun hb r η (n+i)).ledger.index])=_
  rw [hP,hI]

#print axioms virtualBlock_partial
#print axioms virtualBlock_index
end PushyBethe
