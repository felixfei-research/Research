import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped BigOperators
namespace NishimoriMerge
variable {V : Type*} [Fintype V]
def bit (b : Bool) : ℤ := if b then 1 else 0
def sat (edge : V → V → Bool) (x : V → Bool) (i j : V) : ℤ :=
  bit (edge i j == (x i ^^ x j))
def score (edge : V → V → Bool) (x : V → Bool) : ℤ := ∑ i, ∑ j, sat edge x i j
def correct (good : V → Bool) (truth : V → Bool) (edge : V → V → Bool) : Prop :=
  ∀ i j, i ≠ j → good i = true → good j = true → edge i j = (truth i ^^ truth j)
def mark (good truth x : V → Bool) (s : Bool) (i : V) :=
  good i && ((x i ^^ truth i) == s)
def changed (good truth x : V → Bool) (s : Bool) (i : V) :=
  x i ^^ mark good truth x s i
def size (b : V → Bool) : ℤ := ∑ i, bit (b i)

theorem pair_gain (good truth x : V → Bool) (edge : V → V → Bool)
    (hc : correct good truth edge) (s : Bool) (i j : V) :
    bit (mark good truth x s i) * (bit (mark good truth x (!s) j)-bit (!good j)) +
    bit (mark good truth x s j) * (bit (mark good truth x (!s) i)-bit (!good i))
    ≤ sat edge (changed good truth x s) i j - sat edge x i j := by
  classical
  by_cases h : i=j
  · subst j
    cases hgi : good i <;> cases hti : truth i <;> cases hxi : x i <;>
      cases hs : s <;> cases he : edge i i <;>
      simp [bit,sat,changed,mark,hgi,hti,hxi,hs,he]
  · cases hgi : good i <;> cases hgj : good j <;>
      cases hti : truth i <;> cases htj : truth j <;>
      cases hxi : x i <;> cases hxj : x j <;> cases hs : s
    all_goals
      first
      | have he := hc i j h hgi hgj
        simp [bit,sat,changed,mark,hgi,hgj,hti,htj,hxi,hxj,hs,he]
      | cases he : edge i j <;> simp [bit,sat,changed,mark,hgi,hgj,hti,htj,hxi,hxj,hs,he]

theorem score_gain (good truth x : V → Bool) (edge : V → V → Bool)
    (hc : correct good truth edge) (s : Bool) :
    2 * size (mark good truth x s) *
      (size (mark good truth x (!s)) - size (fun i => !good i)) ≤
    score edge (changed good truth x s) - score edge x := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => pair_gain good truth x edge hc s i j))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul] at h
  unfold size score
  linarith only [h]

theorem partition (good truth x : V → Bool) (s : Bool) :
    size (mark good truth x s) + size (mark good truth x (!s)) = size good := by
  unfold size
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases hg : good i <;> cases ht : truth i <;> cases hx : x i <;> cases s <;>
    simp [bit,mark,hg,ht,hx]

theorem size_nonneg (b : V → Bool) : 0 ≤ size b :=
  Finset.sum_nonneg (fun i _ => by unfold bit; split <;> decide)

theorem zero_mark (b : V → Bool) (hz : size b = 0) (i : V) : b i = false := by
  classical
  cases h : b i
  · rfl
  · have hi : bit (b i) ≤ size b := Finset.single_le_sum (f := fun j => bit (b j))
      (fun j _ => by change 0 ≤ bit (b j); unfold bit; split <;> decide) (Finset.mem_univ i)
    simp [bit,h,hz] at hi

theorem all_maximizers (good truth x : V → Bool) (edge : V → V → Bool)
    (hc : correct good truth edge) (hbig : 2*size (fun i => !good i) < size good)
    (hmax : ∀ y, score edge y ≤ score edge x) :
    ∃ s : Bool, ∀ i, good i = true → x i = (truth i ^^ s) := by
  have cut (s : Bool) (hs : size (mark good truth x s) ≤ size (mark good truth x (!s))) :
      size (mark good truth x s) = 0 := by
    have hmajor : 0 < size (mark good truth x (!s)) - size (fun i => !good i) := by
      linarith only [partition good truth x s,hs,hbig]
    by_contra hn
    have hm : 0 < size (mark good truth x s) :=
      lt_of_le_of_ne (size_nonneg _) (Ne.symm hn)
    have hp := mul_pos (mul_pos (show (0:ℤ) < 2 by decide) hm) hmajor
    have hg := score_gain good truth x edge hc s
    have hx := hmax (changed good truth x s)
    linarith
  have select_s : ∃ s : Bool, size (mark good truth x s) ≤ size (mark good truth x (!s)) := by
    rcases le_total (size (mark good truth x false)) (size (mark good truth x true)) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨s,hs⟩ := select_s
  refine ⟨!s, fun i hi => ?_⟩
  have h := zero_mark _ (cut s hs) i
  cases hx : x i <;> cases ht : truth i <;> cases s <;> simp_all [mark]
#print axioms score_gain
#print axioms all_maximizers
end NishimoriMerge
