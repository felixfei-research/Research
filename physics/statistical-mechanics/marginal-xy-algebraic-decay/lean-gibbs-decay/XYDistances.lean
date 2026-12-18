import XYMetric
open Complex
noncomputable section
namespace MarginalXY

lemma shortest_reverse_abs {L : ℕ} (x y : Fin L) :
    |shortestFrom x y| = |shortestFrom y x| := by
  apply le_antisymm
  · obtain ⟨k,hk⟩ := shortest_lift y x
    have h := shortest_le_any_lift x y (-k)
    rw [← abs_neg (shortestFrom y x),hk]
    convert h using 2 <;> ring
  · obtain ⟨k,hk⟩ := shortest_lift x y
    have h := shortest_le_any_lift y x (-k)
    rw [← abs_neg (shortestFrom x y),hk]
    convert h using 2 <;> ring

theorem torus_symm {L : ℕ} (x y : Fin L × Fin L) : torusDistance x y = torusDistance y x := by
  unfold torusDistance torusOffset
  exact le_antisymm (chord_mono_abs _ _ (shortest_reverse_abs _ _).le (shortest_reverse_abs _ _).le)
    (chord_mono_abs _ _ (shortest_reverse_abs _ _).ge (shortest_reverse_abs _ _).ge)

lemma shortest_self {L : ℕ} (x : Fin L) : shortestFrom x x = 0 := by
  unfold shortestFrom residueFrom
  simp

theorem torus_self {L : ℕ} (x : Fin L × Fin L) : torusDistance x x = 0 := by
  simp [torusDistance,torusOffset,chordDistance,shortest_self]

lemma chord_ge_one (p : ℤ × ℤ) (h : p ≠ (0,0)) : 1 ≤ chordDistance p := by
  by_cases h₁ : p.1 = 0
  · have h₂ : p.2 ≠ 0 := fun hz => h (Prod.ext h₁ hz)
    have h₂' : 1 ≤ |(p.2:ℝ)| := by exact_mod_cast Int.one_le_abs h₂
    exact h₂'.trans (abs_snd_le_chord p)
  · have h₁' : 1 ≤ |(p.1:ℝ)| := by exact_mod_cast Int.one_le_abs h₁
    exact h₁'.trans (abs_fst_le_chord p)

theorem torus_ge_one {L : ℕ} (x y : Fin L × Fin L) (h : x ≠ y) : 1 ≤ torusDistance x y := by
  apply chord_ge_one
  intro hz
  apply h
  apply Prod.ext
  · apply shortestFrom_inj x.1
    rw [shortest_self]
    exact (congrArg Prod.fst hz).symm
  · apply shortestFrom_inj x.2
    rw [shortest_self]
    exact (congrArg Prod.snd hz).symm

theorem lattice_triangle (x y z : ℤ × ℤ) :
    latticeDistance x z ≤ latticeDistance x y+latticeDistance y z := by
  unfold latticeDistance
  have he : (x.1-z.1,x.2-z.2) =
    ((x.1-y.1,x.2-y.2):ℤ × ℤ)+((y.1-z.1,y.2-z.2):ℤ × ℤ) := by
    apply Prod.ext <;> dsimp <;> ring
  rw [he]
  exact chord_triangle _ _

theorem lattice_symm (x y : ℤ × ℤ) : latticeDistance x y = latticeDistance y x := by
  unfold latticeDistance chordDistance
  push_cast
  congr 1
  ring

theorem lattice_self (x : ℤ × ℤ) : latticeDistance x x = 0 := by
  simp [latticeDistance,chordDistance]

theorem lattice_ge_one (x y : ℤ × ℤ) (h : x ≠ y) : 1 ≤ latticeDistance x y := by
  apply chord_ge_one
  intro hz
  apply h
  exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst hz)) (sub_eq_zero.mp (congrArg Prod.snd hz))

#print axioms torus_ge_one
#print axioms lattice_ge_one
end MarginalXY
