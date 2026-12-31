import KlingerLabelLedger

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

def LabelBlockOK (R : ReadBlock b k) (L : LabelLedger) : Prop :=
  (∃ base : Finset Address, base⊆R.plan.previous ∧ L.live=base∪R.births ∧
    ∀ B (h : B⊆R.plan.sites), (R.plan.commit B h).tokens=base∪B) ∧
  L.index=R.plan.sites.card-R.remaining.card ∧
  R.plan.sites.card=(if L.parent=[] then VacancyMachine.initialCount b k else b^(k+1))

def LabelMachineOK (M : VacancyMachine b k) (L : LabelLedger) : Prop :=
  match M with
  | .reading R => LabelBlockOK R L
  | .stopped S _ => L.live=∅ ∧ S.tokens=∅

structure LabeledMachine (b k : ℕ) where
  machine : VacancyMachine b k
  ledger : LabelLedger
  ok : LabelMachineOK machine ledger

namespace LabeledMachine

def start (b k : ℕ) : LabeledMachine b k where
  machine := VacancyMachine.start b k
  ledger := LabelLedger.initial
  ok := by
    change LabelBlockOK (ReadBlock.start (initialBlock b k)) LabelLedger.initial
    refine ⟨⟨∅,by simp,by simp [LabelLedger.initial,ReadBlock.start],?_⟩,?_,?_⟩
    · intro B h
      simp [ReadBlock.start,initialBlock]
    · simp [LabelLedger.initial,ReadBlock.start]
    · simp [LabelLedger.initial,ReadBlock.start,initialBlock,VacancyMachine.initialCount,root_region_card]

theorem next_not_live (R : ReadBlock b k) (L : LabelLedger) (h : LabelBlockOK R L) :
    R.nextAddress∉L.live := by
  obtain ⟨⟨base,hbase,he,_⟩,_,_⟩ := h
  rw [he]
  intro hh
  rcases Finset.mem_union.mp hh with hh|hh
  · exact R.next_not_seen (Finset.mem_union_left _ (hbase hh))
  · exact (Finset.mem_sdiff.mp (R.birth_subset hh)).2 R.nextAddress_mem

theorem read_live (L : LabelLedger) (a : Address) (ha : a∉L.live) (bit : Bool) :
    (L.read a ha bit).live=if bit then insert a L.live else L.live := rfl

theorem read_ongoing_ok (R : ReadBlock b k) (L : LabelLedger) (h : LabelBlockOK R L)
    (bit : Bool) (hr : R.rest.Nonempty) :
    LabelBlockOK (R.ongoing bit hr) (L.read R.nextAddress (next_not_live R L h) bit) := by
  obtain ⟨⟨base,hbase,he,hcommit⟩,hi,hsize⟩ := h
  refine ⟨⟨base,hbase,?_,hcommit⟩,?_,hsize⟩
  · rw [read_live,he]
    cases bit <;> simp [ReadBlock.ongoing,ReadBlock.updatedBirths,Finset.insert_union]
  · change L.index+1=R.plan.sites.card-R.rest.card
    rw [hi,R.rest_card]
    have hle:=Finset.card_le_card R.remaining_subset
    have hpos:=Finset.card_pos.mpr R.pending
    omega

theorem read_complete_live (R : ReadBlock b k) (L : LabelLedger) (h : LabelBlockOK R L)
    (bit : Bool) :
    (L.read R.nextAddress (next_not_live R L h) bit).live=(R.completedState bit).tokens := by
  obtain ⟨⟨base,hbase,he,hcommit⟩,hi,hsize⟩ := h
  rw [read_live,he,ReadBlock.completedState,hcommit]
  cases bit <;> simp [ReadBlock.updatedBirths,Finset.insert_union]

def finish (hb : 0<b) (r : LocalRoute b k) (S : SearchState b k) (L : LabelLedger)
    (he : L.live=S.tokens) : LabeledMachine b k := by
  classical
  by_cases h:S.tokens.Nonempty
  · let x:=S.eligibleChoice h
    let t:=r.terminal x (S.available x)
    have hx:=(Finset.mem_filter.mp (S.eligibleChoice_mem h)).2
    have ht:t∈L.live := by rw [he]; exact (Finset.mem_inter.mp (r.toPolicy.legal S x hx).1).1
    refine ⟨.reading (ReadBlock.start (S.nextBlock hb r.toPolicy h)),L.expand t ht,?_⟩
    change LabelBlockOK (ReadBlock.start (S.nextBlock hb r.toPolicy h)) (L.expand t ht)
    refine ⟨⟨S.tokens.erase t,?_,?_,?_⟩,?_,?_⟩
    · intro a ha
      exact S.known (S.live (Finset.mem_erase.mp ha).2)
    · change L.live.erase t=S.tokens.erase t∪∅
      simp [he]
    · intro B hB
      rfl
    · simp [ReadBlock.start,LabelLedger.expand]
    · rw [show (L.expand t ht).parent=L.label t from rfl,if_neg (L.liveNonroot t ht)]
      exact S.nextBlock_count hb r.toPolicy h
  · exact ⟨.stopped S 0,L,⟨he.trans (Finset.not_nonempty_iff_eq_empty.mp h),Finset.not_nonempty_iff_eq_empty.mp h⟩⟩

theorem finish_machine (hb : 0<b) (r : LocalRoute b k) (S : SearchState b k) (L : LabelLedger)
    (he : L.live=S.tokens) : (finish hb r S L he).machine=VacancyMachine.finish hb r.toPolicy S := by
  classical
  unfold finish VacancyMachine.finish
  split_ifs <;> rfl

def step (hb : 0<b) (r : LocalRoute b k) (S : LabeledMachine b k) (bit : Bool) :
    LabeledMachine b k := by
  cases hM:S.machine with
  | stopped V n =>
    have h := S.ok
    rw [hM] at h
    exact ⟨.stopped V (n+1),S.ledger,h⟩
  | reading R =>
    have h := S.ok
    rw [hM] at h
    change LabelBlockOK R S.ledger at h
    let L := S.ledger.read R.nextAddress (next_not_live R S.ledger h) bit
    by_cases hr:R.rest.Nonempty
    · exact ⟨.reading (R.ongoing bit hr),L,read_ongoing_ok R S.ledger h bit hr⟩
    · exact finish hb r (R.completedState bit) L (read_complete_live R S.ledger h bit)

theorem step_machine (hb : 0<b) (r : LocalRoute b k) (S : LabeledMachine b k) (bit : Bool) :
    (step hb r S bit).machine=VacancyMachine.step hb r.toPolicy S.machine bit := by
  rcases S with ⟨M,L,h⟩
  cases M with
  | stopped V n => rfl
  | reading R =>
    simp only [step,VacancyMachine.step]
    split_ifs
    · rfl
    · exact finish_machine hb r _ _ (read_complete_live R L h bit)

#print axioms step_machine
end LabeledMachine
end PushyBethe
