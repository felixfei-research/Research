import LondonActualFermionKineticDensity
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {I:Type*} [Fintype I]

/-- Exact kinetic-form isometry on the physical spin-position
fermionic trial. Actual Cartesian slopes exist a.e. and are L²,
with total energy preserved after all physical particle and spin
labels are summed. -/
theorem actual_london_fermion_kinetic_isometry
    (b:I→E)(y:S→E)(r:S→ℝ)(hsep:∀(i j:S),i≠j→(r i+r j<‖y i-y j‖))
    (F:(S→E)→ℝ)(hF:∀x i,r i≤‖x i‖→F x=0)
    (ζ:(S→Fin 2)→ℂ)
    (hD:∀ᵐx:S→E ∂Measure.pi (fun _:S=>μ),∀i:S,∀j:I,DifferentiableAt ℝ
        (fun t:ℝ=>F (londonSiteLine x i (b j) t)) 0)
    (hL:∀i:S,∀j:I,MemLp (fun x:S→E=>londonSiteSlope F x i (b j)) 2 (Measure.pi (fun _:S=>μ))):
    (∀s k j,Integrable (fun x:S→E=>‖londonFermionSlope y F ζ x s k (b j)‖^2) (Measure.pi (fun _:S=>μ))) ∧
    (∑s:S→Fin 2,∑k:S,∑j:I,∫x:S→E,‖londonFermionSlope y F ζ x s k (b j)‖^2 ∂Measure.pi (fun _:S=>μ))=
      (∑s:S→Fin 2,‖ζ s‖^2)*(∑i:S,∑j:I,∫x:S→E,(londonSiteSlope F x i (b j))^2 ∂Measure.pi (fun _:S=>μ)):=by
  let ν:=Measure.pi (fun _:S=>μ)
  let Q:=fun π:Equiv.Perm S=>londonAssignedEquiv y π
  let T:=fun i:S=>fun j:I=>fun x:S→E=>(londonSiteSlope F x i (b j))^2
  let M:=fun i:S=>fun j:I=>∫x:S→E,T i j x ∂ν
  let C:ℝ:=(Fintype.card (Equiv.Perm S):ℝ)⁻¹
  have hP:∀π:Equiv.Perm S,MeasurePreserving (Q π) ν ν:=fun π=>london_assigned_preserving μ y π
  have hDA:∀ᵐx:S→E ∂ν,∀π:Equiv.Perm S,∀i:S,∀j:I,DifferentiableAt ℝ
      (fun t:ℝ=>F (londonSiteLine (londonAssignedCoordinates y π x) i (b j) t)) 0:=by
    rw [ae_all_iff]
    intro π
    have H:=(hP π).quasiMeasurePreserving.ae hD
    simpa only [Q,london_assigned_equiv_apply] using H
  have hEq:∀(s:S→Fin 2)(k:S)(j:I),
      (fun x:S→E=>‖londonFermionSlope y F ζ x s k (b j)‖^2)=ᶠ[ae ν]
      (fun x=>C*∑π:Equiv.Perm S,T (π.symm k) j (Q π x)*‖ζ (londonSpinPermuted π s)‖^2):=by
    intro s k j
    filter_upwards [hDA] with x hx
    have H:=(actual_london_fermion_kinetic_density y r hsep F hF ζ x s k (b j) (fun π=>hx π _ _)).2
    simpa only [C,T,Q,london_assigned_equiv_apply] using H
  have hInt:∀(s:S→Fin 2)(k:S)(j:I)(π:Equiv.Perm S),Integrable
    (fun x:S→E=>T (π.symm k) j (Q π x)*‖ζ (londonSpinPermuted π s)‖^2) ν:=by
    intro s k j π
    have H:Integrable (T (π.symm k) j) ν:=(hL _ _).integrable_sq
    exact (((hP π).integrable_comp H.aestronglyMeasurable).2 H).mul_const _
  refine ⟨?_,?_⟩
  · intro s k j
    exact ((integrable_finset_sum Finset.univ (fun π _=>hInt s k j π)).const_mul C).congr (hEq s k j).symm
  · have hEach:∀(s:S→Fin 2)(k:S)(j:I),(∫x:S→E,‖londonFermionSlope y F ζ x s k (b j)‖^2 ∂ν)=
        C*(∑π:Equiv.Perm S,M (π.symm k) j*‖ζ (londonSpinPermuted π s)‖^2):=by
      intro s k j
      rw [integral_congr_ae (hEq s k j),integral_const_mul,integral_finset_sum Finset.univ (fun π _=>hInt s k j π)]
      congr 1
      apply Finset.sum_congr rfl
      intro π _
      rw [integral_mul_const,(hP π).integral_comp' (T (π.symm k) j)]
    let Z:=∑s:S→Fin 2,‖ζ s‖^2
    let D:=∑i:S,∑j:I,M i j
    have hZ:∀π:Equiv.Perm S,(∑s:S→Fin 2,‖ζ (londonSpinPermuted π s)‖^2)=Z:=by
      intro π;exact Equiv.sum_comp (londonSpinLabelEquiv π) (fun s=>‖ζ s‖^2)
    have hK:∀π:Equiv.Perm S,(∑k:S,∑j:I,M (π.symm k) j)=D:=by
      intro π;exact Equiv.sum_comp π.symm (fun k=>∑j:I,M k j)
    have hCard:0<(Fintype.card (Equiv.Perm S):ℝ):=by exact_mod_cast Fintype.card_pos
    change (∑s:S→Fin 2,∑k:S,∑j:I,∫x:S→E,‖londonFermionSlope y F ζ x s k (b j)‖^2 ∂ν)=Z*D
    calc
      _=∑s:S→Fin 2,∑k:S,∑j:I,C*(∑π:Equiv.Perm S,M (π.symm k) j*‖ζ (londonSpinPermuted π s)‖^2):=by
        apply Finset.sum_congr rfl;intro s _;apply Finset.sum_congr rfl;intro k _;apply Finset.sum_congr rfl;intro j _;exact hEach s k j
      _=C*(∑s:S→Fin 2,∑k:S,∑j:I,∑π:Equiv.Perm S,M (π.symm k) j*‖ζ (londonSpinPermuted π s)‖^2):=by simp_rw [Finset.mul_sum]
      _=C*(∑π:Equiv.Perm S,∑s:S→Fin 2,∑k:S,∑j:I,M (π.symm k) j*‖ζ (londonSpinPermuted π s)‖^2):=by
        congr 1
        simp_rw [Finset.sum_comm (s:= (Finset.univ:Finset I)) (t:= (Finset.univ:Finset (Equiv.Perm S)))]
        simp_rw [Finset.sum_comm (s:= (Finset.univ:Finset S)) (t:= (Finset.univ:Finset (Equiv.Perm S)))]
        rw [Finset.sum_comm]
      _=C*(∑π:Equiv.Perm S,D*Z):=by
        congr 1
        apply Finset.sum_congr rfl
        intro π _
        simp_rw [←Finset.sum_mul,hK,←Finset.mul_sum,hZ]
      _=Z*D:=by
        rw [Finset.sum_const,nsmul_eq_mul]
        unfold C
        rw [Finset.card_univ]
        field_simp [hCard.ne']

#print axioms actual_london_fermion_kinetic_isometry
end
end LondonLower
