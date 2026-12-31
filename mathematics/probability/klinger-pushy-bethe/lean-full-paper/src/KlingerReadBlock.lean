import KlingerBlockPlan

noncomputable section
namespace PushyBethe

structure ReadBlock (b k : ℕ) where
  plan : VacancyBlock b k
  remaining : Finset Address
  remaining_subset : remaining⊆plan.sites
  pending : remaining.Nonempty
  births : Finset Address
  birth_subset : births⊆plan.sites \ remaining

namespace ReadBlock
variable {b k : ℕ} (R : ReadBlock b k)

def start (B : VacancyBlock b k) : ReadBlock b k where
  plan := B
  remaining := B.sites
  remaining_subset := Finset.Subset.rfl
  pending := B.positive
  births := ∅
  birth_subset := Finset.empty_subset _

def nextAddress : Address := Classical.choose R.pending

theorem nextAddress_mem : R.nextAddress∈R.remaining := Classical.choose_spec R.pending

def actualSeen : Finset Address := R.plan.previous ∪ (R.plan.sites \ R.remaining)

theorem start_seen (B : VacancyBlock b k) : (start B).actualSeen=B.previous := by
  simp [actualSeen,start]

theorem next_not_seen : R.nextAddress∉R.actualSeen := by
  intro h
  rcases Finset.mem_union.mp h with hp|hp
  · exact Finset.disjoint_left.mp R.plan.fresh hp (R.remaining_subset R.nextAddress_mem)
  · exact (Finset.mem_sdiff.mp hp).2 R.nextAddress_mem

def rest : Finset Address := R.remaining.erase R.nextAddress

def updatedBirths (bit : Bool) : Finset Address :=
  if bit then insert R.nextAddress R.births else R.births

theorem rest_subset : R.rest⊆R.plan.sites := fun _ h=>R.remaining_subset (Finset.mem_erase.mp h).2

theorem updatedBirths_subset (bit : Bool) :
    R.updatedBirths bit⊆R.plan.sites \ R.rest := by
  intro a ha
  have old (ha : a∈R.births) : a∈R.plan.sites \ R.rest := by
    have hh := Finset.mem_sdiff.mp (R.birth_subset ha)
    exact Finset.mem_sdiff.mpr ⟨hh.1,fun h=>hh.2 (Finset.mem_erase.mp h).2⟩
  cases bit
  · exact old ha
  · change a∈insert R.nextAddress R.births at ha
    rcases Finset.mem_insert.mp ha with he|ha
    · subst a
      exact Finset.mem_sdiff.mpr ⟨R.remaining_subset R.nextAddress_mem,Finset.notMem_erase _ _⟩
    · exact old ha

theorem updatedBirths_sites (bit : Bool) : R.updatedBirths bit⊆R.plan.sites :=
  fun _ h=>(Finset.mem_sdiff.mp (R.updatedBirths_subset bit h)).1

def ongoing (bit : Bool) (h : R.rest.Nonempty) : ReadBlock b k where
  plan := R.plan
  remaining := R.rest
  remaining_subset := R.rest_subset
  pending := h
  births := R.updatedBirths bit
  birth_subset := R.updatedBirths_subset bit

theorem prior_read_insert :
    R.plan.previous ∪ (R.plan.sites \ R.rest)=insert R.nextAddress R.actualSeen := by
  ext a
  simp only [actualSeen,rest,Finset.mem_union,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]
  by_cases he : a=R.nextAddress
  · subst a
    simp [R.remaining_subset R.nextAddress_mem]
  · simp [he]

theorem partial_seen (bit : Bool) (h : R.rest.Nonempty) :
    (R.ongoing bit h).actualSeen=insert R.nextAddress R.actualSeen :=
  R.prior_read_insert

def completedState (bit : Bool) : SearchState b k :=
  R.plan.commit (R.updatedBirths bit) (R.updatedBirths_sites bit)

theorem completed_seen (bit : Bool) (h : R.rest=∅) :
    (R.completedState bit).geo.exposed=insert R.nextAddress R.actualSeen := by
  rw [completedState,R.plan.commit_exposed,←R.prior_read_insert,h,Finset.sdiff_empty]

theorem updated_births_card (bit : Bool) :
    (R.updatedBirths bit).card=R.births.card+(if bit then 1 else 0) := by
  have hnot : R.nextAddress∉R.births :=
    fun h=>(Finset.mem_sdiff.mp (R.birth_subset h)).2 R.nextAddress_mem
  cases bit
  · simp [updatedBirths]
  · simp [updatedBirths,Finset.card_insert_of_notMem hnot]

theorem rest_card : R.rest.card=R.remaining.card-1 := by
  rw [rest,Finset.card_erase_of_mem R.nextAddress_mem]

end ReadBlock

#print axioms ReadBlock.next_not_seen
#print axioms ReadBlock.partial_seen
#print axioms ReadBlock.completed_seen
#print axioms ReadBlock.updated_births_card
#print axioms ReadBlock.rest_card
end PushyBethe
