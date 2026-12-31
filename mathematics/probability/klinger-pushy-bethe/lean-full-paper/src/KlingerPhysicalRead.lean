import KlingerMachineRange

noncomputable section
namespace PushyBethe
namespace ReadBlock
variable {b k : ℕ} (R : ReadBlock b k)

def agrees (ω : Address → Bool) : Prop :=
  R.births=(R.plan.sites \ R.remaining).filter (fun a=>ω a=true)

theorem start_agrees (B : VacancyBlock b k) (ω : Address→Bool) :
    (start B).agrees ω := by
  simp [agrees,start]

theorem updatedBirths_agrees (ω : Address→Bool) (h : R.agrees ω) :
    R.updatedBirths (ω R.nextAddress)=(R.plan.sites \ R.rest).filter (fun a=>ω a=true) := by
  have hmem := R.remaining_subset R.nextAddress_mem
  unfold agrees at h
  ext a
  simp only [updatedBirths,rest,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_erase]
  by_cases he : a=R.nextAddress
  · subst a
    cases hb:ω R.nextAddress <;> simp [hb,h,hmem,R.nextAddress_mem]
  · by_cases hb:ω R.nextAddress <;> simp [hb,he,h]

theorem ongoing_agrees (ω : Address→Bool) (h : R.agrees ω) (hn : R.rest.Nonempty) :
    (R.ongoing (ω R.nextAddress) hn).agrees ω :=
  R.updatedBirths_agrees ω h

theorem completed_births (ω : Address→Bool) (h : R.agrees ω) (he : R.rest=∅) :
    R.updatedBirths (ω R.nextAddress)=R.plan.sites.filter (fun a=>ω a=true) := by
  rw [R.updatedBirths_agrees ω h,he,Finset.sdiff_empty]

theorem completedState_physical (ω : Address→Bool) (h : R.agrees ω) (he : R.rest=∅) :
    R.completedState (ω R.nextAddress)=
      R.plan.commit (R.plan.sites.filter (fun a=>ω a=true)) (Finset.filter_subset _ _) := by
  unfold completedState
  have hh : (⟨R.updatedBirths (ω R.nextAddress),R.updatedBirths_sites _⟩ : {t : Finset Address // t⊆R.plan.sites}) =
      ⟨R.plan.sites.filter (fun a=>ω a=true),Finset.filter_subset _ _⟩ := Subtype.ext (R.completed_births ω h he)
  exact congrArg (fun T : {t : Finset Address // t⊆R.plan.sites} => R.plan.commit T.val T.property) hh

end ReadBlock

/-- Direct physical traversal of a read block. The oracle is sampled at the
actual next site, never at a future coordinate. -/
def readStep {b k : ℕ} (hb : 0<b) (policy : RoutePolicy b k)
    (ω : Address ⊕ ℕ → Bool) (M : VacancyMachine b k) : VacancyMachine b k :=
  VacancyMachine.step hb policy M (ω M.next)

def physicalMicro {b k : ℕ} (hb : 0<b) (policy : RoutePolicy b k)
    (ω : Address ⊕ ℕ → Bool) : ℕ → VacancyMachine b k
  | 0 => VacancyMachine.start b k
  | n+1 => readStep hb policy ω (physicalMicro hb policy ω n)

theorem physicalMicro_eq_stream {b k : ℕ} (hb : 0<b) (p : RoutePolicy b k)
    (ω : Address ⊕ ℕ → Bool) (n : ℕ) :
    physicalMicro hb p ω n=VacancyMachine.fromStream hb p
      (exposureStream (VacancyMachine.machineExposure hb p) ω) n := by
  have he (m : ℕ) :
      physicalMicro hb p ω m=VacancyMachine.afterHistory hb p
        (exposureHistory (VacancyMachine.machineExposure hb p) ω m) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [physicalMicro,readStep,ih,exposureHistory,VacancyMachine.afterHistory_append]
      rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [physicalMicro,readStep,VacancyMachine.fromStream,←ih]
    have hh := he n
    conv_lhs => rhs; rw [hh]
    rfl

#print axioms ReadBlock.updatedBirths_agrees
#print axioms ReadBlock.completedState_physical
#print axioms physicalMicro_eq_stream
end PushyBethe
