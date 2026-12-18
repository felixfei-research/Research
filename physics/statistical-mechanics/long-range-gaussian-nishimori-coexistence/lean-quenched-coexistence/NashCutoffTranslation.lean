import NashCutoffRayChart
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

private lemma sum_mask_subtype {V : Type*} [Fintype V] (P : V → Prop) [DecidablePred P]
    (f : V → ℝ) :
    (∑ e : V, if P e then f e else 0) = ∑ e : {x // P x}, f e.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

/-- The true finite Gibbs field at an interior shifted block, restricted to the specified
distance cutoff, is precisely the full-line exterior cylinder field. -/
theorem translated_box_cutoff_exact {n : ℕ} (A : Finset ℤ) (t : ℤ) (p : Joint)
    (h : ∀ i ∈ A, 0 ≤ i+t ∧ i+t<n) (i : A) (r : ℕ)
    (hpos : ∀ j : Fin (r+1), 0 ≤ i.val+(j.val:ℤ)+1+t ∧ i.val+(j.val:ℤ)+1+t<n)
    (hneg : ∀ j : Fin (r+1), 0 ≤ i.val-(j.val:ℤ)-1+t ∧ i.val-(j.val:ℤ)-1+t<n) :
    boxCutoffField (chartBlock A t h) p (r+1) (chartBlockEquiv A t h i) =
      boundaryFieldCutoff A i.val (jointMove t p) r := by
  classical
  let T := chartBlock A t h
  let v := internalSite (i.val+t) (h i i.property)
  let left := localPositiveRayEquiv i.val t (r+1) (h i i.property) hpos
  let right := localNegativeRayEquiv i.val t (r+1) (h i i.property) hneg
  let F (e : LocalEdge n) := if e.val.2∈T then 0 else p.1 (internalEdge e)*sign (p.2 (insideSite e.val.2))
  let G (e : LocalEdge n) := if e.val.1∈T then 0 else p.1 (internalEdge e)*sign (p.2 (insideSite e.val.1))
  have E : boxCutoffField T p (r+1) (chartBlockEquiv A t h i) =
      (∑ e : LocalEdge n, if e.val.1=v ∧ incidentRadius e<r+1 then F e else 0) +
      (∑ e : LocalEdge n, if e.val.2=v ∧ incidentRadius e<r+1 then G e else 0) := by
    unfold boxCutoffField
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    change (if incidentRadius e < r+1 then
      ((if e.val.1=v ∧ e.val.2∉T then _ else 0) + (if e.val.2=v ∧ e.val.1∉T then _ else 0)) else 0) = _
    by_cases hr : incidentRadius e < r+1 <;> by_cases h₁ : e.val.1=v <;>
      by_cases h₂ : e.val.2=v <;> by_cases h₃ : e.val.1∈T <;>
      by_cases h₄ : e.val.2∈T <;> simp [F,G,hr,h₁,h₂,h₃,h₄]
  rw [E,sum_mask_subtype,sum_mask_subtype]
  have EL := Fintype.sum_equiv left.symm (fun e=>F e.val) (fun j=>F (left j).val)
    (fun e=>by simp)
  have ER := Fintype.sum_equiv right.symm (fun e=>G e.val) (fun j=>G (right j).val)
    (fun e=>by simp)
  rw [EL,ER,← Finset.sum_add_distrib]
  unfold boundaryFieldCutoff
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have lp : (left j).val = localPositiveRay i.val t (r+1) (h i i.property) hpos j := rfl
  have rn : (right j).val = localNegativeRay i.val t (r+1) (h i i.property) hneg j := rfl
  have P := chartBlock_membership A t (i.val+(j.val:ℤ)+1) h (hpos j)
  have N := chartBlock_membership A t (i.val-(j.val:ℤ)-1) h (hneg j)
  have hP := embedded_internalized_edge (positiveRay i.val j.val) t (h i i.property) (hpos j)
  have hN := embedded_internalized_edge (negativeRay i.val j.val) t (hneg j) (h i i.property)
  unfold F G
  rw [lp,rn]
  change (if internalSite _ (hpos j)∈T then 0 else
      p.1 (internalEdge (localPositiveRay i.val t (r+1) (h i i.property) hpos j))*sign (p.2 (insideSite (internalSite _ (hpos j))))) +
    (if internalSite _ (hneg j)∈T then 0 else
      p.1 (internalEdge (localNegativeRay i.val t (r+1) (h i i.property) hneg j))*sign (p.2 (insideSite (internalSite _ (hneg j))))) = _
  change (internalEdge (localPositiveRay i.val t (r+1) (h i i.property) hpos j)) = _ at hP
  change (internalEdge (localNegativeRay i.val t (r+1) (h i i.property) hneg j)) = _ at hN
  simp only [show T=chartBlock A t h from rfl, P,N,hP,hN,insideSite_internal]
  simp only [jointMove,disorderMove]
  congr 1 <;> split_ifs <;> ring

#print axioms translated_box_cutoff_exact
end NishimoriCoexistence
