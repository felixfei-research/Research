import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

open scoped BigOperators
namespace KennedyFinite

def square (x y : ℝ) : Fin 4 → ℝ := ![x,y,-x,-y]
def triangle (x y : ℝ) : Fin 6 → ℝ := ![x,y,y-x,-x,-y,x-y]
def honey (color : Bool) (x y : ℝ) : Fin 3 → ℝ :=
  if color then ![-x,x-y,y] else ![x,y-x,-y]

def squareRev : Fin 4 → Fin 4 := ![2,3,0,1]
def triangleRev : Fin 6 → Fin 6 := ![3,4,5,0,1,2]

theorem square_reverse (x y : ℝ) (i : Fin 4) :
    square x y (squareRev i) = - square x y i := by
  fin_cases i <;> dsimp [squareRev,square] <;> ring

theorem triangle_reverse (x y : ℝ) (i : Fin 6) :
    triangle x y (triangleRev i) = - triangle x y i := by
  fin_cases i <;> dsimp [triangleRev,triangle] <;> ring

theorem honey_flip_reverse (color : Bool) (x y : ℝ) (i : Fin 3) :
    honey (!color) x y i = - honey color x y i := by
  cases color <;> fin_cases i <;> norm_num [honey] <;> ring

theorem square_sum (x y : ℝ) : ∑ i, square x y i = 0 := by
  simp [Fin.sum_univ_succ, square]
theorem triangle_sum (x y : ℝ) : ∑ i, triangle x y i = 0 := by
  simp [Fin.sum_univ_succ, triangle]
  ring
theorem honey_sum (color : Bool) (x y : ℝ) : ∑ i, honey color x y i = 0 := by
  cases color <;> simp [Fin.sum_univ_succ,honey] <;> ring

/-- Ordinary rule: all q outgoing directions, correction zero. -/
noncomputable def ordinaryDrift {q : ℕ} (D : Fin q → ℝ) : ℝ :=
  (∑ j, D j) / q

/-- Nonbacktracking incoming direction is -D r; the one forbidden outgoing
direction is D r. The correction of an incoming projected direction v is v/(q-2). -/
noncomputable def correction (q : ℕ) (v : ℝ) : ℝ := v / ((q : ℝ)-2)
noncomputable def nbDrift {q : ℕ} (D : Fin q → ℝ) (r : Fin q) : ℝ :=
  (∑ j ∈ Finset.univ.erase r, (D j + correction q (D j) - correction q (-D r))) /
    ((q : ℝ)-1)

theorem ordinary_cancel {q : ℕ} (D : Fin q → ℝ) (hD : ∑ j, D j = 0) : ordinaryDrift D = 0 := by
  simp [ordinaryDrift,hD]

theorem nb_cancel {q : ℕ} (hq : 2 < q) (D : Fin q → ℝ)
    (hD : ∑ j, D j = 0) (r : Fin q) : nbDrift D r = 0 := by
  have hsum : ∑ j ∈ Finset.univ.erase r, D j = - D r := by
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin q))) D (Finset.mem_univ r)
    rw [hD] at h
    linarith
  have hcard : ((Finset.univ.erase r).card : ℝ) = (q : ℝ)-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
  unfold nbDrift correction
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, hsum, hcard]
  have hq' : (2 : ℝ) < q := by exact_mod_cast hq
  have hn : (q : ℝ)-2 ≠ 0 := ne_of_gt (sub_pos.mpr hq')
  field_simp
  <;> ring

theorem square_cancellations (x y : ℝ) :
    ordinaryDrift (square x y) = 0 ∧ ∀ r, nbDrift (square x y) r = 0 :=
  ⟨ordinary_cancel _ (square_sum x y), nb_cancel (by decide) _ (square_sum x y)⟩
theorem triangle_cancellations (x y : ℝ) :
    ordinaryDrift (triangle x y) = 0 ∧ ∀ r, nbDrift (triangle x y) r = 0 :=
  ⟨ordinary_cancel _ (triangle_sum x y), nb_cancel (by decide) _ (triangle_sum x y)⟩
theorem honey_cancellations (color : Bool) (x y : ℝ) :
    ordinaryDrift (honey color x y) = 0 ∧ ∀ r, nbDrift (honey color x y) r = 0 :=
  ⟨ordinary_cancel _ (honey_sum color x y), nb_cancel (by decide) _ (honey_sum color x y)⟩

end KennedyFinite
#print axioms KennedyFinite.square_reverse
#print axioms KennedyFinite.triangle_reverse
#print axioms KennedyFinite.honey_flip_reverse
#print axioms KennedyFinite.square_cancellations
#print axioms KennedyFinite.triangle_cancellations
#print axioms KennedyFinite.honey_cancellations
