import SSHPeierlsCanonicalSeamTrace

noncomputable section
open scoped BigOperators

namespace SSHPeierls

section Seam
variable {β : Type*} [Fintype β] [DecidableEq β]

private theorem not_eq_not_bool {a b : Bool} : ((!a) = (!b)) ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem not_eq_bool {a b : Bool} : ((!a) = b) ↔ a = (!b) := by
  cases a <;> cases b <;> decide

def sameOff (j : β) (s t : β → Bool) : Prop := ∀ i, i ≠ j → s i = t i

theorem sameOff_hole (e : β ≃ β) (j : β) (s t : β → Bool) :
    sameOff j (holeMap e s) (holeMap e t) ↔ sameOff (e j) s t := by
  constructor
  · intro h i hi
    have hj : e.symm i ≠ j := by
      intro hij
      apply hi
      rw [← hij, e.apply_symm_apply]
    have h0 := h (e.symm i) hj
    change ((!(s (e (e.symm i)))) = (!(t (e (e.symm i))))) at h0
    rw [e.apply_symm_apply] at h0
    exact not_eq_not_bool.mp h0
  · intro h i hi
    have he : e i ≠ e j := fun heq => hi (e.injective heq)
    exact not_eq_not_bool.mpr (h (e i) he)

/-- Entry of S⁺ (v=true) or S⁻ (v=false); the row is the output occupation. -/
def ladder (j : β) (v : Bool) : Matrix (β → Bool) (β → Bool) ℂ := by
  classical
  exact fun s t => if s j = v ∧ t j = !v ∧ sameOff j s t then 1 else 0

theorem halfTheta_ladder (e : β ≃ β) (j : β) (v : Bool) :
    halfTheta e (ladder j v) = ladder (e j) (!v) := by
  classical
  ext s t
  unfold halfTheta ladder
  change star (if (!(s (e j))) = v ∧ (!(t (e j))) = (!v) ∧
      sameOff j (holeMap e s) (holeMap e t) then (1 : ℂ) else 0) =
    if s (e j) = !v ∧ t (e j) = !(!v) ∧ sameOff (e j) s t then 1 else 0
  have hh : ((!(s (e j))) = v ∧ (!(t (e j))) = (!v) ∧
      sameOff j (holeMap e s) (holeMap e t)) ↔
    (s (e j) = !v ∧ t (e j) = !(!v) ∧ sameOff (e j) s t) := by
    simp only [not_eq_bool, sameOff_hole]
  simp only [hh]
  split <;> simp

/-- The actual hopping across the seam swaps different occupations; all other coordinates stay fixed. -/
def seamHop (j k : β) : Matrix ((β → Bool) × (β → Bool)) ((β → Bool) × (β → Bool)) ℂ := by
  classical
  exact fun s t => if s.1 j ≠ s.2 k ∧ t.1 j = s.2 k ∧ t.2 k = s.1 j ∧
    sameOff j s.1 t.1 ∧ sameOff k s.2 t.2 then 1 else 0

theorem seamHop_reflected_ladders (e : β ≃ β) (j : β) :
    seamHop j (e j) =
      tensorEntries (ladder j true) (halfTheta e (ladder j true)) +
      tensorEntries (ladder j false) (halfTheta e (ladder j false)) := by
  classical
  rw [halfTheta_ladder, halfTheta_ladder]
  ext s t
  change (if s.1 j ≠ s.2 (e j) ∧ t.1 j = s.2 (e j) ∧ t.2 (e j) = s.1 j ∧
      sameOff j s.1 t.1 ∧ sameOff (e j) s.2 t.2 then (1 : ℂ) else 0) =
    (ladder j true s.1 t.1) * (ladder (e j) (!true) s.2 t.2) +
      (ladder j false s.1 t.1) * (ladder (e j) (!false) s.2 t.2)
  unfold ladder
  by_cases hL : sameOff j s.1 t.1 <;> by_cases hR : sameOff (e j) s.2 t.2
  all_goals
    cases hs₁ : s.1 j <;> cases hs₂ : s.2 (e j) <;>
      cases ht₁ : t.1 j <;> cases ht₂ : t.2 (e j) <;>
      norm_num [hL, hR, hs₁, hs₂, ht₁, ht₂]

private def holeEquiv (e : β ≃ β) : (β → Bool) ≃ (β → Bool) where
  toFun := holeMap e
  invFun := holeMap e.symm
  left_inv := holeMap_inverse e
  right_inv s := by simpa only [Equiv.symm_symm] using holeMap_inverse e.symm s

/-- Conjugation and particle-hole reflection preserve matrix-product order, not reverse it. -/
theorem halfTheta_mul (e : β ≃ β) (U V : Matrix (β → Bool) (β → Bool) ℂ) :
    halfTheta e (U*V) = halfTheta e U * halfTheta e V := by
  ext s t
  change star ((U*V) (holeMap e s) (holeMap e t)) =
    (halfTheta e U * halfTheta e V) s t
  rw [Matrix.mul_apply, star_sum, Matrix.mul_apply]
  simp only [star_mul, halfTheta]
  -- Reindex the internal occupation, with no transpose or order reversal.
  calc
    (∑ x, star (V x (holeMap e t)) * star (U (holeMap e s) x)) =
        ∑ x, star (U (holeMap e s) x) * star (V x (holeMap e t)) := by
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    _ = _ := ((holeEquiv e).sum_comp
      (fun x => star (U (holeMap e s) x) * star (V x (holeMap e t)))).symm

end Seam
end SSHPeierls
