import NashCutoffTranslation
import NashInfiniteSpecification
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

private lemma chart_order {n : ℕ} {A : Finset ℤ} {t : ℤ}
    (h : ∀ i ∈ A, 0 ≤ i+t ∧ i+t<n) (i j : A) :
    (chartBlockEquiv A t h i).val < (chartBlockEquiv A t h j).val ↔ i.val<j.val := by
  change (i.val+t).toNat < (j.val+t).toNat ↔ i.val<j.val
  have hi := (h i i.property).1
  have hj := (h j j.property).1
  omega

private def chartEnergyEdges {n : ℕ} (A : Finset ℤ) (t : ℤ)
    (h : ∀ i ∈ A, 0 ≤ i+t ∧ i+t<n) :
    {x : A×A // x.1.val<x.2.val} ≃
      {e : LocalEdge n // e.val.1∈chartBlock A t h ∧ e.val.2∈chartBlock A t h} where
  toFun x := ⟨internalizedEdge (insideEdge x.val.1 x.val.2 x.property) t (h x.val.1 x.val.1.property)
    (h x.val.2 x.val.2.property), (chartBlockEquiv A t h x.val.1).property,
      (chartBlockEquiv A t h x.val.2).property⟩
  invFun e := by
    let L := chartBlockEquiv A t h
    let a : chartBlock A t h := ⟨e.val.val.1,e.property.1⟩
    let b : chartBlock A t h := ⟨e.val.val.2,e.property.2⟩
    exact ⟨(L.symm a,L.symm b),(chart_order h _ _).mp (by
      change (L (L.symm a)).val < (L (L.symm b)).val
      simpa only [Equiv.apply_symm_apply] using e.val.property)⟩
  left_inv x := by
    apply Subtype.ext
    change ((chartBlockEquiv A t h).symm (chartBlockEquiv A t h x.val.1),
      (chartBlockEquiv A t h).symm (chartBlockEquiv A t h x.val.2))=_
    simp
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    change ((chartBlockEquiv A t h ((chartBlockEquiv A t h).symm ⟨e.val.val.1,e.property.1⟩)).val,
      (chartBlockEquiv A t h ((chartBlockEquiv A t h).symm ⟨e.val.val.2,e.property.2⟩)).val)=_
    simp

private lemma sum_dite_subtype {V : Type*} [Fintype V] (P : V → Prop) [DecidablePred P]
    (f : {x // P x} → ℝ) :
    (∑ e : V, if h : P e then f ⟨e,h⟩ else 0) = ∑ e : {x // P x}, f e := by
  classical
  have H := Finset.sum_subtype (p:=P) (F:=inferInstance) (Finset.univ.filter fun e=>P e) (by simp)
    (fun e=> if h : P e then f ⟨e,h⟩ else 0)
  rw [Finset.sum_filter] at H
  have L : (∑ e : V, if P e then if h : P e then f ⟨e,h⟩ else 0 else 0) =
      (∑ e : V, if h : P e then f ⟨e,h⟩ else 0) := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : P e <;> simp [he]
  rw [L] at H
  simpa only [dif_pos (Subtype.property _)] using H

theorem translated_box_inside_exact {n : ℕ} (A : Finset ℤ) (t : ℤ) (p : Joint)
    (h : ∀ i ∈ A, 0 ≤ i+t ∧ i+t<n) (s : Spin A) :
    boxInnerEnergy (chartBlock A t h) (internalDisorder n p.1)
      (s ∘ (chartBlockEquiv A t h).symm) =
      infiniteInsideEnergy A (jointMove t p).1 s := by
  classical
  unfold boxInnerEnergy infiniteInsideEnergy
  rw [← Fintype.sum_prod_type (fun x : A × A => if H : x.1.val<x.2.val then
      (jointMove t p).1 (insideEdge x.1 x.2 H)*sign (s x.1)*sign (s x.2) else 0)]
  rw [sum_dite_subtype (fun e : LocalEdge n => e.val.1∈chartBlock A t h ∧ e.val.2∈chartBlock A t h)
      (fun e => internalDisorder n p.1 e.val * sign ((s ∘ (chartBlockEquiv A t h).symm) ⟨e.val.val.1,e.property.1⟩)
        * sign ((s ∘ (chartBlockEquiv A t h).symm) ⟨e.val.val.2,e.property.2⟩)),
    sum_dite_subtype (fun x : A×A => x.1.val<x.2.val)
      (fun x => (jointMove t p).1 (insideEdge x.val.1 x.val.2 x.property)*sign (s x.val.1)*sign (s x.val.2))]
  apply Fintype.sum_equiv (chartEnergyEdges A t h).symm
  intro e
  obtain ⟨e,rfl⟩ := (chartEnergyEdges A t h).surjective e
  rw [Equiv.symm_apply_apply]
  change _ = p.1 (edgeMove t (insideEdge e.val.1 e.val.2 e.property))*sign (s e.val.1)*sign (s e.val.2)
  simp only [internalDisorder,chartEnergyEdges,Equiv.coe_fn_mk,embedded_internalized_edge,
    Function.comp_apply]
  congr 2
  all_goals first | rfl | exact congrArg (fun v=>s v) (Equiv.symm_apply_apply _ _) | exact congrArg (fun v=>sign (s v)) (Equiv.symm_apply_apply _ _)

#print axioms translated_box_inside_exact
end NishimoriCoexistence
