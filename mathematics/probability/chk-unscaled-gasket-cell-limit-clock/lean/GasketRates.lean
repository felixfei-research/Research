import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

open scoped BigOperators
namespace CHK
abbrev Anchor (d : ℕ) := Fin d → ℕ
variable {d : ℕ}

def succAt (p : Anchor d) (i : Fin d) : Anchor d :=
  fun j => p j + if j = i then 1 else 0
def predAt (p : Anchor d) (i : Fin d) : Anchor d :=
  fun j => p j - if j = i then 1 else 0

def port (p : Anchor d) : Option (Fin d) → Anchor d
  | none => p
  | some i => succAt p i

def positiveAxes (v : Anchor d) : Finset (Fin d) := Finset.univ.filter fun i => 0 < v i

def incident (v : Anchor d) : Finset (Anchor d) :=
  insert v ((positiveAxes v).image (predAt v))

theorem mem_incident_iff (v p : Anchor d) :
    p ∈ incident v ↔ ∃ i, port p i = v := by
  classical
  simp only [incident, Finset.mem_insert, Finset.mem_image, positiveAxes, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨i,hi,rfl⟩)
    · exact ⟨none,rfl⟩
    · refine ⟨some i, ?_⟩
      funext j
      by_cases e : j=i
      · subst j
        simp [port, succAt, predAt]; omega
      · simp [port, succAt, predAt, e]
  · rintro ⟨i,hi⟩
    cases i with
    | none => exact Or.inl hi
    | some i =>
      have he := congrFun hi i
      simp [port, succAt] at he
      right
      refine ⟨i, by omega, ?_⟩
      funext j
      have hj := congrFun hi j
      by_cases e : j=i
      · subst j
        simp [predAt]; omega
      · simp [predAt,e]
        simpa [port,succAt,e] using hj.symm

theorem actual_incidence (v : Anchor d) :
    (incident v).card = 1 + (positiveAxes v).card := by
  classical
  have hinj : Set.InjOn (predAt v) (positiveAxes v : Set (Fin d)) := by
    intro i hi j hj h
    by_contra hn
    have he := congrFun h i
    have hh : 0 < v i := by simpa [positiveAxes] using hi
    simp [predAt, hn] at he
    omega
  have hm : v ∉ (positiveAxes v).image (predAt v) := by
    intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    have hh : 0 < v i := by simpa [positiveAxes] using hi
    have he' := congrFun he i
    simp [predAt] at he'
    omega
  rw [incident, Finset.card_insert_of_notMem hm, Finset.card_image_of_injOn hinj, Nat.add_comm]

noncomputable def portRate (v p q : Anchor d) : ℝ :=
  if p ∈ incident v ∧ q ∈ incident v ∧ p ≠ q then 2 / ((incident v).card : ℝ) else 0

theorem portRate_symmetric (v p q : Anchor d) : portRate v p q = portRate v q p := by
  simp only [portRate]
  by_cases h : p ∈ incident v ∧ q ∈ incident v ∧ p ≠ q
  · rw [if_pos h, if_pos ⟨h.2.1,h.1,Ne.symm h.2.2⟩]
  · rw [if_neg h, if_neg (fun k => h ⟨k.2.1,k.1,Ne.symm k.2.2⟩)]

theorem boundary_incidence_rate (v p q : Anchor d) (hp : p ∈ incident v)
    (hq : q ∈ incident v) (hne : p ≠ q) :
    portRate v p q = 2 / (1 + ((positiveAxes v).card : ℝ)) := by
  rw [portRate, if_pos ⟨hp,hq,hne⟩, actual_incidence]
  simp only [Nat.cast_add, Nat.cast_one]

end CHK
#print axioms CHK.mem_incident_iff
#print axioms CHK.actual_incidence
#print axioms CHK.boundary_incidence_rate
