import LondonActualFermionKineticIsometry
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]

/-- Full clamped unit-charge Coulomb potential, including nuclear
repulsion, written with half the double off-diagonal sum. -/
def londonPhysicalCoulombPotential (y q:S→E):ℝ:=
  -(∑i:S,∑j:S,‖q i-y j‖⁻¹) +
    (1/2:ℝ)*(∑i:S,∑j∈Finset.univ.erase i,‖q i-q j‖⁻¹) +
    (1/2:ℝ)*(∑i:S,∑j∈Finset.univ.erase i,‖y i-y j‖⁻¹)

def londonFullNeutralPotential (y x:S→E):ℝ:=
  (1/2:ℝ)*(∑i:S,∑j∈Finset.univ.erase i,londonNeutralPairPotential (y j-y i) (x i) (x j))

lemma london_offdiag_sum_full {A:Type*} [AddCommMonoid A](f:S→S→A):
    (∑i:S,∑j∈Finset.univ.erase i,f i j)=∑i:S,∑j:S,if i=j then 0 else f i j:=by
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_erase_add Finset.univ (fun j=>if i=j then (0:A) else f i j) (Finset.mem_univ i)]
  simp only [if_true,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [if_neg (Finset.mem_erase.mp hj).1.symm]

/-- Literal exchange invariance of the full physical Coulomb
Hamiltonian potential under all electron permutations. -/
theorem actual_london_physical_coulomb_permutation (y q:S→E)(π:Equiv.Perm S):
    londonPhysicalCoulombPotential y (fun i=>q (π i))=londonPhysicalCoulombPotential y q:=by
  unfold londonPhysicalCoulombPotential
  have hA:(∑i:S,∑j:S,‖q (π i)-y j‖⁻¹)=∑i:S,∑j:S,‖q i-y j‖⁻¹:=
    Equiv.sum_comp π (fun i=>∑j:S,‖q i-y j‖⁻¹)
  rw [hA]
  have hR:(∑i:S,∑j∈Finset.univ.erase i,‖q (π i)-q (π j)‖⁻¹)=∑i:S,∑j∈Finset.univ.erase i,‖q i-q j‖⁻¹:=by
    rw [london_offdiag_sum_full,london_offdiag_sum_full]
    have hI:∀i:S,(∑j:S,if i=j then (0:ℝ) else ‖q (π i)-q (π j)‖⁻¹)=∑j:S,if π i=j then 0 else ‖q (π i)-q j‖⁻¹:=by
      intro i
      calc
        _=∑j:S,if π i=π j then (0:ℝ) else ‖q (π i)-q (π j)‖⁻¹:=by
          apply Finset.sum_congr rfl
          intro j _;by_cases h:i=j <;> simp [h,π.injective.eq_iff]
        _=_:=Equiv.sum_comp π (fun j=>if π i=j then 0 else ‖q (π i)-q j‖⁻¹)
    simp_rw [hI]
    exact Equiv.sum_comp π (fun i=>∑j:S,if i=j then 0 else ‖q i-q j‖⁻¹)
  rw [hR]

lemma london_half_offdiag_symmetric (f:S→S→ℝ):
    (∑i:S,∑j∈Finset.univ.erase i,f j i)=(∑i:S,∑j∈Finset.univ.erase i,f i j):=by
  rw [london_offdiag_sum_full,london_offdiag_sum_full,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _;by_cases h:i=j
  · subst j;simp
  · simp [h,Ne.symm h]

/-- Exact identification of the assigned physical potential with
the sum of on-site nuclear attractions and the full literal
neutral interactions; no approximation or counting factor is
hidden in this equality. -/
theorem actual_london_coulomb_neutral_decomposition (y x:S→E):
    londonPhysicalCoulombPotential y (x+y)=-(∑i:S,‖x i‖⁻¹)+londonFullNeutralPotential y x:=by
  unfold londonPhysicalCoulombPotential londonFullNeutralPotential
  let A:=fun i j:S=>‖x i+y i-y j‖⁻¹
  let B:=fun i j:S=>‖(x i+y i)-(x j+y j)‖⁻¹
  let C:=fun i j:S=>‖y i-y j‖⁻¹
  have hA:(∑i:S,∑j:S,A i j)=(∑i:S,‖x i‖⁻¹)+(∑i:S,∑j∈Finset.univ.erase i,A i j):=by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_erase_add Finset.univ (A i) (Finset.mem_univ i)]
    simp [A,add_comm]
  have hN:∀i j:S,londonNeutralPairPotential (y j-y i) (x i) (x j)=C i j+B i j-A i j-A j i:=by
    intro i j
    unfold londonNeutralPairPotential A B C
    rw [show y j-y i= -(y i-y j) by abel,norm_neg,
      show -(y i-y j)+x j-x i= -((x i+y i)-(x j+y j)) by abel,norm_neg,
      show -(y i-y j)+x j=x j+y j-y i by abel,
      show -(y i-y j)-x i= -(x i+y i-y j) by abel,norm_neg]
    ring
  change -(∑i:S,∑j:S,A i j)+(1/2:ℝ)*(∑i:S,∑j∈Finset.univ.erase i,B i j)+
    (1/2:ℝ)*(∑i:S,∑j∈Finset.univ.erase i,C i j)=_
  rw [hA]
  simp_rw [hN,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [london_half_offdiag_symmetric A]
  ring

/-- The preceding multiplier isometry applies to the actual
Coulomb potential, including the clamped nuclear repulsion. -/
theorem actual_london_fermion_coulomb_isometry
    (y:S→E)(r:S→ℝ)(hsep:∀(i j:S),i≠j→(r i+r j≤‖y i-y j‖))
    (F:(S→E)→ℝ)(hF:∀x i,r i≤‖x i‖→F x=0)
    (ζ:(S→Fin 2)→ℂ)
    (hI:Integrable (fun x:S→E=>(F x)^2*(-(∑i:S,‖x i‖⁻¹)+londonFullNeutralPotential y x))
      (Measure.pi (fun _:S=>μ))):
    (∀s,Integrable (fun x:S→E=>‖londonFermionTrial y F ζ x s‖^2*londonPhysicalCoulombPotential y x)
      (Measure.pi (fun _:S=>μ))) ∧
    (∑s:S→Fin 2,∫x:S→E,‖londonFermionTrial y F ζ x s‖^2*londonPhysicalCoulombPotential y x ∂Measure.pi (fun _:S=>μ))=
      (∑s:S→Fin 2,‖ζ s‖^2)*(∫x:S→E,(F x)^2*(-(∑i:S,‖x i‖⁻¹)+londonFullNeutralPotential y x)
      ∂Measure.pi (fun _:S=>μ)):=by
  have H:=actual_london_fermion_multiplier_energy μ y r hsep F hF ζ (londonPhysicalCoulombPotential y)
    (fun π x=>actual_london_physical_coulomb_permutation y x π) (by simpa only [actual_london_coulomb_neutral_decomposition] using hI)
  simpa only [actual_london_coulomb_neutral_decomposition] using H

#print axioms actual_london_physical_coulomb_permutation
#print axioms actual_london_coulomb_neutral_decomposition
#print axioms actual_london_fermion_coulomb_isometry
end
end LondonLower
