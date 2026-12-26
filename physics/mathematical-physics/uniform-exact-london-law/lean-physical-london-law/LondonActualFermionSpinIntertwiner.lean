import LondonActualFermionIsometry
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E]
variable {S:Type*} [Fintype S] [DecidableEq S]

def londonSpinTensorKernel (U:Fin 2→Fin 2→ℂ)(s t:S→Fin 2):ℂ:=
  ∏i:S,U (s i) (t i)

def londonSpinTensorAction (U:Fin 2→Fin 2→ℂ)(ζ:(S→Fin 2)→ℂ)(s:S→Fin 2):ℂ:=
  ∑t:S→Fin 2,londonSpinTensorKernel U s t*ζ t

lemma london_spin_kernel_permutation (U:Fin 2→Fin 2→ℂ)(π:Equiv.Perm S)(s t:S→Fin 2):
    londonSpinTensorKernel U (londonSpinPermuted π s) (londonSpinPermuted π t)=londonSpinTensorKernel U s t:=by
  unfold londonSpinTensorKernel londonSpinPermuted
  exact Equiv.prod_comp π (fun i=>U (s i) (t i))

lemma london_spin_action_permutation (U:Fin 2→Fin 2→ℂ)(π:Equiv.Perm S)
    (ζ:(S→Fin 2)→ℂ)(s:S→Fin 2):
    londonSpinTensorAction U ζ (londonSpinPermuted π s)
      =londonSpinTensorAction U (fun t=>ζ (londonSpinPermuted π t)) s:=by
  unfold londonSpinTensorAction
  calc
    _=∑t:S→Fin 2,londonSpinTensorKernel U (londonSpinPermuted π s) (londonSpinPermuted π t)*ζ (londonSpinPermuted π t):=
      (Equiv.sum_comp (londonSpinLabelEquiv π) (fun t=>londonSpinTensorKernel U (londonSpinPermuted π s) t*ζ t)).symm
    _=_:=by simp_rw [london_spin_kernel_permutation]

/-- The actual antisymmetric position-spin embedding intertwines
simultaneous spin rotations exactly. This is stronger than just
preserving the dimension or a bookkeeping of fixed spin labels:
it holds for every common complex 2×2 spin matrix, hence for all
SU(2) rotations as required for sector transport. -/
theorem actual_london_fermion_spin_intertwines (y:S→E)(F:(S→E)→ℝ)
    (ζ:(S→Fin 2)→ℂ)(U:Fin 2→Fin 2→ℂ)(x:S→E)(s:S→Fin 2):
    londonFermionTrial y F (londonSpinTensorAction U ζ) x s=
      londonSpinTensorAction U (londonFermionTrial y F ζ x) s:=by
  unfold londonFermionTrial
  simp only [londonFermionTerm,london_spin_action_permutation]
  let C:= (londonFermionNormalization S:ℂ)
  let A:=fun π:Equiv.Perm S=>londonPermutationSign π*(F (londonAssignedCoordinates y π x):ℂ)
  change C*(∑π:Equiv.Perm S,A π*londonSpinTensorAction U (fun t=>ζ (londonSpinPermuted π t)) s)
    =londonSpinTensorAction U (fun t=>C*∑π:Equiv.Perm S,A π*ζ (londonSpinPermuted π t)) s
  unfold londonSpinTensorAction
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro π _
  ring

#print axioms actual_london_fermion_spin_intertwines
end
end LondonLower
