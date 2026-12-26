import LondonActualFermionAlgebra
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]

def londonAssignedEquiv (y:S→E)(π:Equiv.Perm S):(S→E)≃ᵐ(S→E):=
  (MeasurableEquiv.piCongrLeft (fun _:S=>E) π.symm).trans (MeasurableEquiv.subRight y)

lemma london_assigned_equiv_apply (y:S→E)(π:Equiv.Perm S)(x:S→E):
    londonAssignedEquiv y π x=londonAssignedCoordinates y π x:=by
  funext i
  change ((Equiv.piCongrLeft (fun _:S=>E) π.symm) x i)-y i=x (π i)-y i
  rw [Equiv.piCongrLeft_apply]
  simp

lemma london_assigned_preserving (y:S→E)(π:Equiv.Perm S):
    MeasurePreserving (londonAssignedEquiv y π) (Measure.pi (fun _:S=>μ)) (Measure.pi (fun _:S=>μ)):=by
  have H:=(measurePreserving_add_right (Measure.pi (fun _:S=>μ)) (-y)).comp (measurePreserving_piCongrLeft (fun _:S=>μ) π.symm)
  convert H using 1
  funext x i
  rw [london_assigned_equiv_apply]
  change x (π i)-y i = ((Equiv.piCongrLeft (fun _:S=>E) π.symm) x i)+(-y i)
  rw [Equiv.piCongrLeft_apply,sub_eq_add_neg]
  simp

def londonSpinLabelEquiv (π:Equiv.Perm S):(S→Fin 2)≃(S→Fin 2):=
    (Equiv.piCongrLeft (fun _:S=>Fin 2) π).symm

lemma london_spin_label_equiv_apply (π:Equiv.Perm S)(s:S→Fin 2):
    londonSpinLabelEquiv π s=londonSpinPermuted π s:=rfl

/-- Exact diagonal energy identity for the true antisymmetric wave
and any permutation-invariant physical spin-independent multiplier.
The spin-labelled finite sum and the actual affine Haar coordinate
assignments are evaluated, not hypothesized. -/
theorem actual_london_fermion_multiplier_energy
    (y:S→E)(r:S→ℝ)(hsep:∀(i j:S),i≠j→(r i+r j≤‖y i-y j‖))
    (F:(S→E)→ℝ)(hF:∀x i,r i≤‖x i‖→F x=0)
    (ζ:(S→Fin 2)→ℂ)(V:(S→E)→ℝ)
    (hV:∀(π:Equiv.Perm S)(x:S→E),V (fun i=>x (π i))=V x)
    (hI:Integrable (fun x:S→E=>(F x)^2*V (x+y)) (Measure.pi (fun _:S=>μ))):
    (∀s,Integrable (fun x:S→E=>‖londonFermionTrial y F ζ x s‖^2*V x) (Measure.pi (fun _:S=>μ))) ∧
    (∑s:S→Fin 2,∫x:S→E,‖londonFermionTrial y F ζ x s‖^2*V x ∂Measure.pi (fun _:S=>μ))=
      (∑s:S→Fin 2,‖ζ s‖^2)*(∫x:S→E,(F x)^2*V (x+y) ∂Measure.pi (fun _:S=>μ)):=by
  let ν:=Measure.pi (fun _:S=>μ)
  let T:=fun x:S→E=>(F x)^2*V (x+y)
  let Q:=fun π:Equiv.Perm S=>londonAssignedEquiv y π
  let M:=∫x:S→E,T x ∂ν
  let C:ℝ:=(Fintype.card (Equiv.Perm S):ℝ)⁻¹
  have hP:∀π:Equiv.Perm S,MeasurePreserving (Q π) ν ν:=fun π=>london_assigned_preserving μ y π
  have hVread:∀(π:Equiv.Perm S)(x:S→E),V (Q π x+y)=V x:=by
    intro π x
    have H:Q π x+y=(fun i=>x (π i)):=by
      funext i
      unfold Q
      rw [london_assigned_equiv_apply]
      change x (π i)-y i+y i=_;abel
    rw [H,hV]
  have hEq:∀s:S→Fin 2,(fun x:S→E=>‖londonFermionTrial y F ζ x s‖^2*V x)=
      (fun x=>C*∑π:Equiv.Perm S,T (Q π x)*‖ζ (londonSpinPermuted π s)‖^2):=by
    intro s
    funext x
    rw [actual_london_fermion_trial_density y r hsep F hF ζ x s,mul_assoc,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    unfold T
    rw [hVread,london_assigned_equiv_apply]
    ring
  have hInt:∀(s:S→Fin 2)(π:Equiv.Perm S),Integrable (fun x:S→E=>T (Q π x)*‖ζ (londonSpinPermuted π s)‖^2) ν:=by
    intro s π
    have H:Integrable (T ∘ Q π) ν:=((hP π).integrable_comp hI.aestronglyMeasurable).2 hI
    exact H.mul_const _
  refine ⟨?_,?_⟩
  · intro s;rw [hEq];exact (integrable_finset_sum Finset.univ (fun π _=>hInt s π)).const_mul _
  · have hEach:∀s:S→Fin 2,(∫x:S→E,‖londonFermionTrial y F ζ x s‖^2*V x ∂ν)=
        C*(∑π:Equiv.Perm S,M*‖ζ (londonSpinPermuted π s)‖^2):=by
      intro s
      change (∫x, (fun x:S→E=>‖londonFermionTrial y F ζ x s‖^2*V x) x ∂ν)=_
      rw [hEq s,integral_const_mul,integral_finset_sum Finset.univ (fun π _=>hInt s π)]
      congr 1
      apply Finset.sum_congr rfl
      intro π _
      rw [integral_mul_const,(hP π).integral_comp' T]
    let Z:=∑s:S→Fin 2,‖ζ s‖^2
    have hZ:∀π:Equiv.Perm S,(∑s:S→Fin 2,‖ζ (londonSpinPermuted π s)‖^2)=Z:=by
      intro π;exact Equiv.sum_comp (londonSpinLabelEquiv π) (fun s=>‖ζ s‖^2)
    have hCard:0<(Fintype.card (Equiv.Perm S):ℝ):=by exact_mod_cast Fintype.card_pos
    change (∑s:S→Fin 2,∫x:S→E,‖londonFermionTrial y F ζ x s‖^2*V x ∂ν)=Z*M
    calc
      _=∑s:S→Fin 2,C*(∑π:Equiv.Perm S,M*‖ζ (londonSpinPermuted π s)‖^2):=Finset.sum_congr rfl (fun s _=>hEach s)
      _=C*(∑s:S→Fin 2,∑π:Equiv.Perm S,M*‖ζ (londonSpinPermuted π s)‖^2):=by rw [Finset.mul_sum]
      _=C*(∑π:Equiv.Perm S,∑s:S→Fin 2,M*‖ζ (londonSpinPermuted π s)‖^2):=by rw [Finset.sum_comm]
      _=C*(∑π:Equiv.Perm S,M*Z):=by
        congr 1
        apply Finset.sum_congr rfl
        intro π _
        rw [←Finset.mul_sum,hZ]
      _=Z*M:=by
        rw [Finset.sum_const,nsmul_eq_mul]
        unfold C
        rw [Finset.card_univ]
        field_simp [hCard.ne']

/-- Actual antisymmetrization is isometric, including the original
complex spin tensor. For normalized spatial and spin factors its
full physical position-spin L² norm is one. -/
theorem actual_london_fermion_norm_isometry
    (y:S→E)(r:S→ℝ)(hsep:∀(i j:S),i≠j→(r i+r j≤‖y i-y j‖))
    (F:(S→E)→ℝ)(hF:∀x i,r i≤‖x i‖→F x=0)
    (hFLp:MemLp F 2 (Measure.pi (fun _:S=>μ)))
    (ζ:(S→Fin 2)→ℂ):
    (∀s,Integrable (fun x:S→E=>‖londonFermionTrial y F ζ x s‖^2) (Measure.pi (fun _:S=>μ))) ∧
    (∑s:S→Fin 2,∫x:S→E,‖londonFermionTrial y F ζ x s‖^2 ∂Measure.pi (fun _:S=>μ))=
      (∑s:S→Fin 2,‖ζ s‖^2)*(∫x:S→E,(F x)^2 ∂Measure.pi (fun _:S=>μ)):=by
  have H:=actual_london_fermion_multiplier_energy μ y r hsep F hF ζ (fun _=>1) (fun _ _=>rfl) (by simpa using hFLp.integrable_sq)
  simpa using H

#print axioms actual_london_fermion_multiplier_energy
#print axioms actual_london_fermion_norm_isometry
end
end LondonLower
