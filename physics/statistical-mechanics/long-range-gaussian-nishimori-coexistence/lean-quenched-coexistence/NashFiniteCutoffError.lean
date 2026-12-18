import NashIncidentVariance
import NashFiniteBlockSpecification
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def outerBoxSpin (n : ℕ) (A : Finset (Fin n)) (p : Joint) :
    Spin {j : Fin n // j∉A} := fun j=>p.2 (insideSite j.val)

def boxCrossTerm {n : ℕ} (A : Finset (Fin n)) (p : Joint) (i : A) (e : LocalEdge n) : ℝ :=
  (if e.val.1=i.val ∧ e.val.2∉A then p.1 (internalEdge e)*sign (p.2 (insideSite e.val.2)) else 0) +
  (if e.val.2=i.val ∧ e.val.1∉A then p.1 (internalEdge e)*sign (p.2 (insideSite e.val.1)) else 0)

def boxCutoffField {n : ℕ} (A : Finset (Fin n)) (p : Joint) (R : ℕ) (i : A) : ℝ :=
  ∑ e : LocalEdge n, if incidentRadius e<R then boxCrossTerm A p i e else 0

def boxFarIncident {n : ℕ} (A : Finset (Fin n)) (i : A) (R : ℕ) : Finset (LocalEdge n) :=
  Finset.univ.filter fun e=>R ≤ incidentRadius e ∧
    ((e.val.1=i.val ∧ e.val.2∉A) ∨ (e.val.2=i.val ∧ e.val.1∉A))

def gaugeBondTerm {n : ℕ} (p : Joint) (e : LocalEdge n) : ℝ :=
  p.1 (internalEdge e)*(sign (p.2 (insideSite e.val.1))*sign (p.2 (insideSite e.val.2)))

lemma box_full_field_sum {n : ℕ} (A : Finset (Fin n)) (p : Joint) (i : A) :
    boxField A (internalDisorder n p.1) (outerBoxSpin n A p) i =
      ∑ e : LocalEdge n,boxCrossTerm A p i e := by
  unfold boxField boxCrossTerm internalDisorder outerBoxSpin
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> rfl

lemma box_cutoff_gap_exact {n : ℕ} (A : Finset (Fin n)) (p : Joint) (R : ℕ) (i : A) :
    |boxField A (internalDisorder n p.1) (outerBoxSpin n A p) i-boxCutoffField A p R i| =
      |∑ e ∈ boxFarIncident A i R,gaugeBondTerm p e| := by
  have H :
      (∑ e : LocalEdge n,boxCrossTerm A p i e)-boxCutoffField A p R i =
        (∑ e ∈ boxFarIncident A i R,boxCrossTerm A p i e) := by
    unfold boxCutoffField boxFarIncident
    rw [← Finset.sum_sub_distrib,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h₁ : e.val.1=i.val ∧ e.val.2∉A <;> by_cases h₂ : e.val.2=i.val ∧ e.val.1∉A <;>
      by_cases hR : incidentRadius e<R <;> simp [h₁,h₂,hR,boxCrossTerm,not_le.mpr]
  have E : ∑ e ∈ boxFarIncident A i R,gaugeBondTerm p e =
      sign (p.2 (insideSite i.val))*(∑ e ∈ boxFarIncident A i R,boxCrossTerm A p i e) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have He := (Finset.mem_filter.mp he).2.2
    rcases He with H₁|H₂
    · have H₂ : ¬(e.val.2=i.val ∧ e.val.1∉A) := fun H₂=>H₂.2 (H₁.1.symm ▸ i.property)
      unfold gaugeBondTerm boxCrossTerm
      rw [if_pos H₁, if_neg H₂, H₁.1]
      ring
    · have H₁ : ¬(e.val.1=i.val ∧ e.val.2∉A) := fun H₁=>H₁.2 (H₂.1.symm ▸ i.property)
      unfold gaugeBondTerm boxCrossTerm
      rw [if_neg H₁, if_pos H₂, H₂.1]
      ring
  rw [box_full_field_sum,H,E,abs_mul,sign_abs,one_mul]

theorem actual_finite_box_field_cutoff_error (n : ℕ) (α β : ℝ) (ha : 1<α)
    (A : Finset (Fin n)) (i : A) (R : ℕ) {δ : ℝ} (hδ : 0<δ) :
    (∫ p,|boxField A (internalDisorder n p.1) (outerBoxSpin n A p) i-boxCutoffField A p R i|
      ∂finiteJoint n α β)  ≤  δ + 2*distanceVarianceTail α R*((4*δ)⁻¹+|β|) := by
  simp_rw [box_cutoff_gap_exact]
  exact actual_finite_site_tail_mean n α β ha i.val R (boxFarIncident A i R)
    (fun e he=>by
      have H := (Finset.mem_filter.mp he).2
      exact ⟨H.2.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1),H.1⟩) hδ

#print axioms actual_finite_box_field_cutoff_error
end NishimoriCoexistence
