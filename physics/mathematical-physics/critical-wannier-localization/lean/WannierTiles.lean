import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

namespace WannierTiles

inductive Sign | plus | minus

def expand : Sign → List Sign
  | .plus => [.plus,.plus,.plus,.minus]
  | .minus => [.plus,.minus,.minus,.minus]

def tile : ℕ → Sign → List Sign
  | 0, s => [s]
  | j+1, .plus => tile j .plus ++ tile j .plus ++ tile j .plus ++ tile j .minus
  | j+1, .minus => tile j .plus ++ tile j .minus ++ tile j .minus ++ tile j .minus

def sigma (xs : List Sign) : List Sign := xs.flatMap expand

theorem tile_substitution (j : ℕ) (s : Sign) :
    sigma (tile j s) = tile (j+1) s := by
  induction j generalizing s with
  | zero => cases s <;> rfl
  | succ j ih =>
    have ha (u v : List Sign) : sigma (u ++ v) = sigma u ++ sigma v := List.flatMap_append
    cases s <;> simp only [tile, ha] <;> simp only [ih, tile]

theorem tile_length (j : ℕ) (s : Sign) : (tile j s).length = 4^j := by
  induction j generalizing s with
  | zero => cases s <;> rfl
  | succ j ih =>
    cases s <;> simp only [tile,List.length_append,ih,pow_succ] <;> ring

def chargeOf : Sign → ℤ
  | .plus => 1
  | .minus => -1

def charge (xs : List Sign) : ℤ := (xs.map chargeOf).sum

theorem tile_charge (j : ℕ) (s : Sign) : charge (tile j s) = chargeOf s * 2^j := by
  induction j generalizing s with
  | zero => cases s <;> rfl
  | succ j ih =>
    have hh (u v : List Sign) : charge (u++v) = charge u + charge v := by
      simp [charge]
    cases s <;> simp only [tile,hh,ih,chargeOf,pow_succ] <;> ring

theorem right_nesting (j : ℕ) : ∃ xs, tile (j+1) .plus = tile j .plus ++ xs := by
  refine ⟨tile j .plus ++ tile j .plus ++ tile j .minus, ?_⟩
  simp [tile, List.append_assoc]

theorem left_nesting (j : ℕ) : ∃ xs, tile (j+1) .minus = xs ++ tile j .minus :=
  ⟨tile j .plus ++ tile j .minus ++ tile j .minus, rfl⟩

theorem aligned_predecessor (b m : ℤ) (hm : 0 < m) :
    ∃ k : ℤ, b ≤ k*m-1 ∧ k*m+m-1 < b+3*m := by
  refine ⟨b/m+1, ?_⟩
  have h₁ := Int.emod_nonneg b (ne_of_gt hm)
  have h₂ := Int.emod_lt_of_pos b hm
  have h₃ := Int.emod_add_mul_ediv b m
  rw [mul_comm m] at h₃
  rw [add_mul, one_mul]
  omega

end WannierTiles
#print axioms WannierTiles.tile_substitution
#print axioms WannierTiles.tile_length
#print axioms WannierTiles.tile_charge
#print axioms WannierTiles.left_nesting
#print axioms WannierTiles.right_nesting
#print axioms WannierTiles.aligned_predecessor
