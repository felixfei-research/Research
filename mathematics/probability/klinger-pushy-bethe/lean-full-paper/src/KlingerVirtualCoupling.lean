import KlingerLabelPersistence

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace PushyBethe
variable {b k : ℕ}

def virtualStream (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool) : ℕ→Bool :=
  exposureStream (LabeledMachine.exposure hb r) η

def virtualPhysicalField (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool) : Address ⊕ ℕ→Bool :=
  streamRealization (VacancyMachine.machineExposure hb r.toPolicy) (virtualStream hb r η)

def virtualRun (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool) (n : ℕ) : LabeledMachine b k :=
  LabeledMachine.streamRun hb r (virtualStream hb r η) n

theorem virtualRun_machine (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool) (n : ℕ) :
    (virtualRun hb r η n).machine=physicalMicro hb r.toPolicy (virtualPhysicalField hb r η) n := by
  rw [virtualRun,LabeledMachine.streamRun_machine,physicalMicro_eq_stream,virtualPhysicalField,exposureStream_realization]

theorem virtualRun_bit (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool) (n : ℕ) :
    virtualStream hb r η n=η (virtualRun hb r η n).next := by
  unfold virtualStream exposureStream virtualRun LabeledMachine.streamRun
  rw [exposureHistory_streamHistory]
  rfl

theorem virtualRun_succ (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool) (n : ℕ) :
    virtualRun hb r η (n+1)=LabeledMachine.step hb r (virtualRun hb r η n) (η (virtualRun hb r η n).next) := by
  unfold virtualRun
  rw [LabeledMachine.streamRun_succ,←virtualRun,←virtualRun_bit hb r η n]

theorem virtualRun_actual_bit (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool) (n : ℕ) :
    virtualPhysicalField hb r η (virtualRun hb r η n).machine.next=η (virtualRun hb r η n).next := by
  rw [←virtualRun_bit hb r η n,virtualPhysicalField]
  have h : (virtualRun hb r η n).machine.next =
      (VacancyMachine.machineExposure hb r.toPolicy).site (streamHistory (virtualStream hb r η) n) := by
    unfold virtualRun LabeledMachine.streamRun
    rw [LabeledMachine.afterHistory_machine]
    rfl
  rw [h,streamRealization_read]

theorem virtualStream_law (hb : 0<b) (r : LocalRoute b k) (p : ℝ≥0) (hp : p≤1) :
    (siteVacancyLaw (Address ⊕ ℕ) p hp).map (virtualStream hb r)=vacancyStreamLaw p hp :=
  exposureStream_iid _ p hp

theorem virtualRun_true_label (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool) (n : ℕ)
    {R : ReadBlock b k} (hR : (virtualRun hb r η n).machine=.reading R)
    (h : η (Sum.inl (virtualRun hb r η n).ledger.nextLabel)=true) :
    (virtualRun hb r η (n+1)).ledger.label R.nextAddress=(virtualRun hb r η n).ledger.nextLabel := by
  rw [virtualRun_succ]
  have he : (virtualRun hb r η n).next=Sum.inl (virtualRun hb r η n).ledger.nextLabel := by
    unfold LabeledMachine.next
    rw [hR]
  rw [he,h]
  exact LabeledMachine.step_label_read hb r _ hR

#print axioms virtualRun_machine
#print axioms virtualRun_actual_bit
#print axioms virtualStream_law
end PushyBethe
