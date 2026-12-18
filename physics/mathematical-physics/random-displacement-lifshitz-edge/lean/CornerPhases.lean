import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

open scoped BigOperators
namespace CornerPhases

abbrev Cube (d : ℕ) := Fin d → Bool
def origin {d : ℕ} : Cube d := fun _ => false
def bit (a b : Bool) : Bool := if b then !a else a
def phase {d : ℕ} (s v : Cube d) : Cube d := fun k => bit (s k) (v k)
def flip {d : ℕ} (i : Fin d) (v : Cube d) : Cube d :=
  fun k => if k = i then !(v k) else v k

def Matched {d : ℕ} (label : Cube d → Cube d) : Prop :=
  ∀ (v : Cube d) (i : Fin d), label (flip i v) = flip i (label v)

theorem phase_matched {d : ℕ} (s : Cube d) : Matched (phase s) := by
  intro v i
  funext k
  by_cases h : k=i
  · subst k
    simp only [phase,flip]
    cases s i <;> cases v i <;> rfl
  · simp [phase,flip,h]

theorem phase_origin {d : ℕ} (s : Cube d) : phase s origin = s := rfl

theorem forced_phase {d : ℕ} {label : Cube d → Cube d} (h : Matched label) :
    label = phase (label origin) := by
  classical
  have aux (S : Finset (Fin d)) (v : Cube d) (hv : ∀ i, i ∉ S → v i = false) :
      label v = phase (label origin) v := by
    induction S using Finset.induction_on generalizing v with
    | empty =>
      have he : v = origin := funext fun k => hv k (Finset.notMem_empty k)
      rw [he,phase_origin]
    | @insert i S hi ih =>
      cases hb : v i with
      | false =>
        apply ih v
        intro k hk
        by_cases he : k=i
        · simpa [he] using hb
        · exact hv k (by simp [he,hk])
      | true =>
        have hs : ∀ k, k ∉ S → flip i v k = false := by
          intro k hk
          by_cases he : k=i
          · simp [flip,he,hb]
          · simp [flip,he,hv k (by simp [he,hk])]
        have he : flip i (flip i v) = v := by
          funext k
          by_cases hk : k=i <;> simp [flip,hk]
        calc
          label v = flip i (label (flip i v)) := by
            rw [← h,he]
          _ = flip i (phase (label origin) (flip i v)) := by rw [ih _ hs]
          _ = phase (label origin) v := by rw [← phase_matched,he]
  funext v
  exact aux Finset.univ v (by simp)

def phaseEquiv {d : ℕ} (s : Cube d) : Cube d ≃ Cube d := by
  have h : Function.Involutive (phase s) := by
    intro v
    funext k
    change bit (s k) (bit (s k) (v k)) = v k
    cases s k <;> cases v k <;> rfl
  exact ⟨phase s, phase s, h.leftInverse, h.rightInverse⟩

def labelEquiv (d : ℕ) : Cube d ≃ {f : Cube d → Cube d // Matched f} where
  toFun s := ⟨phase s, phase_matched s⟩
  invFun f := f.val origin
  left_inv := phase_origin
  right_inv := fun f => Subtype.ext (forced_phase f.property).symm

noncomputable instance instFiniteLabels (d : ℕ) :
    Fintype {f : Cube d → Cube d // Matched f} :=
  Fintype.ofEquiv (Cube d) (labelEquiv d)

theorem phase_weight {d : ℕ} (s : Cube d) (p : Cube d → ℝ) :
    (∏ v, p (phase s v)) = ∏ c, p c := by
  classical
  exact Equiv.prod_comp (phaseEquiv s) p

theorem weighted_total (d : ℕ) (p : Cube d → ℝ) :
    (∑ f : {f : Cube d → Cube d // Matched f}, ∏ v, p (f.val v)) =
      (2:ℝ)^d * ∏ c, p c := by
  classical
  rw [← Equiv.sum_comp (labelEquiv d) (fun f => ∏ v, p (f.val v))]
  change (∑ s : Cube d, ∏ v, p (phase s v)) = _
  simp_rw [phase_weight]
  simp [Cube]

end CornerPhases
#print axioms CornerPhases.forced_phase
#print axioms CornerPhases.labelEquiv
#print axioms CornerPhases.weighted_total
