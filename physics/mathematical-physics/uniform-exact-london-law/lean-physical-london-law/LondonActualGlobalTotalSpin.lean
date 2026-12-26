import LondonActualGlobalWeakTrialData
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {S:Type*}[Fintype S][DecidableEq S]

def londonSpinPermutationInvariant (A:(S→Fin 2)→(S→Fin 2)→ℂ):Prop:=
  ∀(π:Equiv.Perm S)(s t:S→Fin 2),A (londonSpinPermuted π s) (londonSpinPermuted π t)=A s t

lemma london_matrix_spin_action_permutation (A:(S→Fin 2)→(S→Fin 2)→ℂ)
    (hA:londonSpinPermutationInvariant A)(π:Equiv.Perm S)(ζ:(S→Fin 2)→ℂ)(s:S→Fin 2):
    londonSpinMatrixAction A ζ (londonSpinPermuted π s)=
      londonSpinMatrixAction A (fun t=>ζ (londonSpinPermuted π t)) s:=by
  unfold londonSpinMatrixAction
  calc
    _=∑t:S→Fin 2,A (londonSpinPermuted π s) (londonSpinPermuted π t)*ζ (londonSpinPermuted π t):=
      (Equiv.sum_comp (londonSpinLabelEquiv π) (fun t=>A (londonSpinPermuted π s) t*ζ t)).symm
    _=_:=by simp_rw [hA π]

/-- Spin antisymmetrization intertwines every permutation-invariant
finite spin matrix, including the actual total-spin square. -/
theorem actual_london_fermion_spin_matrix_intertwines
    {E:Type*}[NormedAddCommGroup E](y:S→E)(P:(S→E)→ℝ)(ζ:(S→Fin 2)→ℂ)
    (A:(S→Fin 2)→(S→Fin 2)→ℂ)(hA:londonSpinPermutationInvariant A)(q:S→E)(s:S→Fin 2):
    londonFermionTrial y P (londonSpinMatrixAction A ζ) q s=
      londonSpinMatrixAction A (londonFermionTrial y P ζ q) s:=by
  unfold londonFermionTrial
  simp only [londonFermionTerm,london_matrix_spin_action_permutation A hA]
  let C:= (londonFermionNormalization S:ℂ)
  let B:=fun π:Equiv.Perm S=>londonPermutationSign π*(P (londonAssignedCoordinates y π q):ℂ)
  change C*(∑π:Equiv.Perm S,B π*londonSpinMatrixAction A (fun t=>ζ (londonSpinPermuted π t)) s)
    =londonSpinMatrixAction A (fun t=>C*∑π:Equiv.Perm S,B π*ζ (londonSpinPermuted π t)) s
  unfold londonSpinMatrixAction
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro π _
  ring

lemma london_spin_matrix_eigen_trial
    {E:Type*}[NormedAddCommGroup E](y:S→E)(P:(S→E)→ℝ)(ζ:(S→Fin 2)→ℂ)
    (A:(S→Fin 2)→(S→Fin 2)→ℂ)(hA:londonSpinPermutationInvariant A)(c:ℂ)
    (hE:∀s,londonSpinMatrixAction A ζ s=c*ζ s)(q:S→E)(s:S→Fin 2):
    londonSpinMatrixAction A (londonFermionTrial y P ζ q) s=c*londonFermionTrial y P ζ q s:=by
  rw [←actual_london_fermion_spin_matrix_intertwines y P ζ A hA]
  have H:londonSpinMatrixAction A ζ=fun s=>c*ζ s:=funext hE
  unfold londonFermionTrial londonFermionTerm
  rw [H]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  ring

/-- Conventional spin-one-half total angular momentum square
(in units ℏ=1), from the exchange identity
S² = N(2−N)/4 I + 1/2 ∑_{i,j} P_{ij}.
The sum includes P_{ii}=I. No model-dependent Hamiltonian enters. -/
def londonTotalSpinSquare (s t:S→Fin 2):ℂ:=
    ((Fintype.card S:ℝ)*(2-(Fintype.card S:ℝ))/4:ℝ) *
      (if s=t then 1 else 0) +
    (1/2:ℂ)*(∑i:S,∑j:S,if t=londonSpinPermuted (Equiv.swap i j) s then 1 else 0)

lemma london_swap_conjugate_apply (π:Equiv.Perm S)(i j k:S):
    π (Equiv.swap i j k)=Equiv.swap (π i) (π j) (π k):=by
  by_cases h:k=i
  · subst k;simp
  · by_cases h':k=j
    · subst k;simp
    · have H1:π k≠π i:=fun H=>h (π.injective H)
      have H2:π k≠π j:=fun H=>h' (π.injective H)
      rw [Equiv.swap_apply_of_ne_of_ne h h',Equiv.swap_apply_of_ne_of_ne H1 H2]

lemma london_spin_exchange_permutation (π:Equiv.Perm S)(s t:S→Fin 2)(i j:S):
    (if londonSpinPermuted π t=londonSpinPermuted (Equiv.swap i j) (londonSpinPermuted π s) then (1:ℂ) else 0)
      =(if t=londonSpinPermuted (Equiv.swap (π i) (π j)) s then 1 else 0):=by
  have H:londonSpinPermuted (Equiv.swap i j) (londonSpinPermuted π s)=
    londonSpinPermuted π (londonSpinPermuted (Equiv.swap (π i) (π j)) s):=by
    funext k;unfold londonSpinPermuted;rw [london_swap_conjugate_apply]
  rw [H]
  have hEq:londonSpinPermuted π t=londonSpinPermuted π (londonSpinPermuted (Equiv.swap (π i) (π j)) s) ↔
      t=londonSpinPermuted (Equiv.swap (π i) (π j)) s:=by
        change (londonSpinLabelEquiv π t=londonSpinLabelEquiv π (londonSpinPermuted (Equiv.swap (π i) (π j)) s)) ↔ _
        exact (londonSpinLabelEquiv π).injective.eq_iff
  rw [if_congr hEq rfl rfl]

theorem actual_london_total_spin_square_permutation:
    londonSpinPermutationInvariant (londonTotalSpinSquare (S:=S)):=by
  intro π s t
  unfold londonTotalSpinSquare
  have H:londonSpinPermuted π s=londonSpinPermuted π t ↔ s=t:=(londonSpinLabelEquiv π).injective.eq_iff
  rw [if_congr H rfl rfl]
  simp_rw [london_spin_exchange_permutation]
  congr 1
  congr 1
  calc
    _=∑i:S,∑j:S,if t=londonSpinPermuted (Equiv.swap (π i) j) s then (1:ℂ) else 0:=by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp π (fun j:S=>if t=londonSpinPermuted (Equiv.swap (π i) j) s then (1:ℂ) else 0)
    _=_:=Equiv.sum_comp π (fun i:S=>∑j:S,if t=londonSpinPermuted (Equiv.swap i j) s then (1:ℂ) else 0)

#print axioms actual_london_fermion_spin_matrix_intertwines
#print axioms london_spin_matrix_eigen_trial
#print axioms actual_london_total_spin_square_permutation
end
end LondonLower
