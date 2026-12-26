import LondonActualIMSPhysicalForm

namespace LondonLower
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I J K:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def imsAssignmentCount (ν:I→J)(j:J):ℕ:=(Finset.univ.filter (fun a=>ν a=j)).card

theorem actual_ims_assignment_count_total (ν:I→J):
    ∑j,imsAssignmentCount ν j=Fintype.card I:=by
  unfold imsAssignmentCount
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

theorem actual_ims_atomic_exterior_count (ν:I→Option J):
    (∑j,imsAssignmentCount ν (some j))+imsAssignmentCount ν none=Fintype.card I:=by
  have h:=actual_ims_assignment_count_total ν
  rw [Fintype.sum_option] at h
  exact (add_comm _ _).trans h

/-- Actual scalar product cutoff is invariant under any permutation
within the assignment groups. -/
theorem actual_ims_cutoff_permutation (χ:J→(K→ℝ)→ℝ)(ν:I→J)(σ:I≃I)
    (hσ:∀a,ν (σ a)=ν a)(x:IMSPosition I K):
    imsPhysicalCutoff χ ν (fun a=>x (σ a))=imsPhysicalCutoff χ ν x:=by
  unfold imsPhysicalCutoff imsProduct imsParticleCutoffs
  calc
    (∏ a,χ (ν a) (x (σ a)))=(∏ a,χ (ν (σ a)) (x (σ a))):=by
      apply Finset.prod_congr rfl
      intro a _
      rw [hσ]
    _=∏ a,χ (ν a) (x a):=σ.prod_comp (fun a=>χ (ν a) (x a))

/-- The overall permutation law, including a simultaneous spin action
as a real linear map and a fermionic sign, survives localization.
Supports remain assigned; no spin symmetry claim for permutations
mixing assignment colors. -/
theorem actual_ims_localized_permutation (χ:J→(K→ℝ)→ℝ)(ν:I→J)(σ:I≃I)
    (hσ:∀a,ν (σ a)=ν a)(ψ:IMSPosition I K→H)(x:IMSPosition I K)
    (spin:H→ₗ[ℝ]H)(sgn:ℝ)
    (hψ:ψ (fun a=>x (σ a))=sgn • spin (ψ x)):
    imsPhysicalState χ ν ψ (fun a=>x (σ a))=sgn • spin (imsPhysicalState χ ν ψ x):=by
  unfold imsPhysicalState
  rw [actual_ims_cutoff_permutation χ ν σ hσ x,hψ,map_smul,smul_comm]

#print axioms actual_ims_assignment_count_total
#print axioms actual_ims_atomic_exterior_count
#print axioms actual_ims_cutoff_permutation
#print axioms actual_ims_localized_permutation
end
end LondonLower
