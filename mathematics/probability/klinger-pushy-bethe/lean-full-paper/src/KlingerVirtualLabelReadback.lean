import KlingerVirtualTokenLabel

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

theorem virtualSeen_iff (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (n : ℕ) (a : Address ⊕ ℕ) :
    a∈(virtualRun hb r η n).machine.seen ↔ ∃ j<n,(virtualRun hb r η j).machine.next=a := by
  induction n with
  | zero => simp [virtualRun,LabeledMachine.streamRun,LabeledMachine.afterHistory,streamHistory,LabeledMachine.start,VacancyMachine.start_seen_empty]
  | succ n ih =>
    rw [virtualRun_succ,LabeledMachine.step_machine,VacancyMachine.seen_step,Set.mem_insert_iff,ih]
    constructor
    · rintro (he|⟨j,hj,h⟩)
      · exact ⟨n,by omega,he.symm⟩
      · exact ⟨j,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      rcases lt_or_eq_of_le (show j≤n by omega) with hj|rfl
      · exact Or.inr ⟨j,hj,h⟩
      · exact Or.inl h.symm

theorem virtualNext_injective (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool) :
    Function.Injective (fun n=> (virtualRun hb r η n).next) :=
  streamSite_inj (LabeledMachine.exposure hb r) (virtualStream hb r η)

theorem virtualPhysicalNext_injective (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool) :
    Function.Injective (fun n=> (virtualRun hb r η n).machine.next) := by
  intro i j h
  apply streamSite_inj (VacancyMachine.machineExposure hb r.toPolicy) (virtualStream hb r η)
  unfold virtualRun LabeledMachine.streamRun at h
  dsimp only at h
  rw [LabeledMachine.afterHistory_machine,LabeledMachine.afterHistory_machine] at h
  exact h

theorem virtualToken_site_seen (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (v : VirtualToken hb r η) :
    Sum.inl v.site∈(virtualRun hb r η (blockTime b k v.val)).machine.seen := by
  rw [virtualRun_machine,blockTime,physicalMicro_block_boundary hb r.toPolicy _ _
    (fun j hj=>active_prior hb r _ v.val v.property hj.le),VacancyMachine.finish_seen]
  let S := physicalSearchRun hb r.toPolicy (virtualPhysicalField hb r η) v.val
  exact ⟨v.site,S.known (S.live (consumedToken_mem hb r _ v.val v.property)),rfl⟩

theorem virtualLabel_read_at_consumption (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (v : VirtualToken hb r η) (j : ℕ) (hj:j<blockTime b k v.val)
    (hsite : (virtualRun hb r η j).machine.next=Sum.inl v.site) :
    (virtualRun hb r η j).next=Sum.inl (virtualTokenLabel v) ∧ η (Sum.inl (virtualTokenLabel v))=true := by
  have hbit : virtualPhysicalField hb r η (Sum.inl v.site)=true := by
    have htok:=consumedToken_mem hb r (virtualPhysicalField hb r η) v.val v.property
    have hocc:=physicalRun_occupation hb r.toPolicy (virtualPhysicalField hb r η) v.val
    change v.site∈(physicalSearchRun hb r.toPolicy (virtualPhysicalField hb r η) v.val).tokens at htok
    rw [hocc.2] at htok
    exact (Finset.mem_filter.mp htok).2.1
  have hη : η (virtualRun hb r η j).next=true := by rw [←virtualRun_actual_bit hb r η j,hsite,hbit]
  obtain ⟨R,hR,hRS⟩ : ∃ R, (virtualRun hb r η j).machine=.reading R ∧ R.nextAddress=v.site := by
    cases he:(virtualRun hb r η j).machine with
    | stopped S n => rw [he] at hsite; contradiction
    | reading R =>
      rw [he] at hsite
      exact ⟨R,rfl,Sum.inl.inj hsite⟩
  have hNext : (virtualRun hb r η j).next=Sum.inl (virtualRun hb r η j).ledger.nextLabel := by
    unfold LabeledMachine.next
    rw [hR]
  rw [hNext] at hη
  have hL := virtualRun_true_label hb r η j hR hη
  rw [hRS] at hL
  have hSeen : Sum.inl v.site∈(virtualRun hb r η (j+1)).machine.seen :=
    (virtualSeen_iff hb r η (j+1) _).mpr ⟨j,by omega,hsite⟩
  have hStable := LabeledMachine.streamRun_label_stable hb r (virtualStream hb r η)
    (by omega : j+1≤blockTime b k v.val) v.site hSeen
  change (virtualRun hb r η (blockTime b k v.val)).ledger.label v.site=
    (virtualRun hb r η (j+1)).ledger.label v.site at hStable
  have he := (virtualToken_label_data hb r η v).1
  rw [hStable,hL] at he
  rw [hNext,he]
  exact ⟨rfl,hη⟩

theorem virtualTokenLabel_injective (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool) :
    Function.Injective (virtualTokenLabel (hb:=hb) (r:=r) (η:=η)) := by
  intro u v he
  obtain ⟨i,hi,his⟩ := (virtualSeen_iff hb r η _ _).mp (virtualToken_site_seen hb r η u)
  obtain ⟨j,hj,hjs⟩ := (virtualSeen_iff hb r η _ _).mp (virtualToken_site_seen hb r η v)
  have hiL := (virtualLabel_read_at_consumption hb r η u i hi his).1
  have hjL := (virtualLabel_read_at_consumption hb r η v j hj hjs).1
  have hij : i=j := virtualNext_injective hb r η (hiL.trans (he ▸ hjL.symm))
  rw [hij,hjs] at his
  exact actualToken_site_inj hb r _ (Sum.inl.inj his).symm

#print axioms virtualLabel_read_at_consumption
#print axioms virtualTokenLabel_injective
end PushyBethe
