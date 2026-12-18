import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace SignedTFIM

def cycleDistFromOrigin {M : ℕ} [NeZero M] (x : ZMod M) : ℕ := min x.val (-x).val

theorem cycleDist_neg {M : ℕ} [NeZero M] (x : ZMod M) :
    cycleDistFromOrigin (-x)=cycleDistFromOrigin x := by
  rw [cycleDistFromOrigin,neg_neg,min_comm]
  rfl

theorem cycleDist_intCast_le {M : ℕ} [NeZero M] (z : ℤ) :
    cycleDistFromOrigin (z : ZMod M) ≤ z.natAbs := by
  cases z with
  | ofNat z =>
    rw [show Int.ofNat z = (z : ℤ) by rfl, Int.cast_natCast]
    change cycleDistFromOrigin ((z : ℕ) : ZMod M) ≤ z
    calc
      _ ≤ (z : ZMod M).val := min_le_left _ _
      _ ≤ z := by rw [ZMod.val_natCast M z]; exact Nat.mod_le _ _
  | negSucc z =>
    have h : ((Int.negSucc z : ℤ) : ZMod M) = -(↑(z+1) : ZMod M) := by simp
    rw [h,cycleDist_neg]
    change cycleDistFromOrigin (((z+1 : ℕ)) : ZMod M) ≤ z+1
    calc
      _ ≤ ((z+1 : ℕ) : ZMod M).val := min_le_left _ _
      _ ≤ z+1 := by rw [ZMod.val_natCast M (z+1)]; exact Nat.mod_le _ _

theorem cycleDist_intCast_attained {M : ℕ} [NeZero M] (x : ZMod M) :
    ∃ z : ℤ, (z : ZMod M)=x ∧ z.natAbs=cycleDistFromOrigin x := by
  by_cases h : x.val ≤ (-x).val
  · exact ⟨(x.val : ℤ),by simp,by rw [Int.natAbs_natCast, cycleDistFromOrigin,min_eq_left h]⟩
  · refine ⟨-(((-x).val : ℕ) : ℤ), by simp, ?_⟩
    rw [Int.natAbs_neg,Int.natAbs_natCast,cycleDistFromOrigin,min_eq_right (Nat.le_of_not_ge h)]

theorem cycleDist_add_le {M : ℕ} [NeZero M] (x y : ZMod M) :
    cycleDistFromOrigin (x+y) ≤ cycleDistFromOrigin x+cycleDistFromOrigin y := by
  obtain ⟨z,hz,hdz⟩ := cycleDist_intCast_attained x
  obtain ⟨w,hw,hdw⟩ := cycleDist_intCast_attained y
  have H := (cycleDist_intCast_le (M := M) (z+w)).trans (Int.natAbs_add_le z w)
  rwa [Int.cast_add,hz,hw,hdz,hdw] at H

theorem cycleDist_le_either_arc {M : ℕ} [NeZero M] (x : ZMod M) :
    cycleDistFromOrigin x ≤ x.val ∧ cycleDistFromOrigin x ≤ M-x.val := by
  constructor
  · exact min_le_left _ _
  · by_cases hz : x=0
    · subst x; simp [cycleDistFromOrigin]
    · letI : NeZero x := ⟨hz⟩
      rw [← ZMod.val_neg_of_ne_zero x]
      exact min_le_right _ _

theorem cycleWeightDifference_le_arcs {M : ℕ} [NeZero M] (x y l : ZMod M) (γ δ : ℝ)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    |γ*(cycleDistFromOrigin (x-l)*δ)-γ*(cycleDistFromOrigin (y-l)*δ)| ≤ γ*((y-x).val*δ) ∧
    |γ*(cycleDistFromOrigin (x-l)*δ)-γ*(cycleDistFromOrigin (y-l)*δ)| ≤ γ*((M-(y-x).val : ℕ)*δ) := by
  have hl := cycleDist_add_le (x-l) (y-x)
  rw [show (x-l)+(y-x)=y-l by ring] at hl
  have hr := cycleDist_add_le (y-l) (x-y)
  rw [show (y-l)+(x-y)=x-l by ring, show x-y= -(y-x) by ring,cycleDist_neg] at hr
  have hab : |(cycleDistFromOrigin (x-l) : ℝ)-cycleDistFromOrigin (y-l)| ≤
      cycleDistFromOrigin (y-x) := by
    rw [abs_le]
    exact ⟨by linarith [show (cycleDistFromOrigin (y-l):ℝ) ≤ cycleDistFromOrigin (x-l)+cycleDistFromOrigin (y-x) by exact_mod_cast hl],
      by linarith [show (cycleDistFromOrigin (x-l):ℝ) ≤ cycleDistFromOrigin (y-l)+cycleDistFromOrigin (y-x) by exact_mod_cast hr]⟩
  have hu := cycleDist_le_either_arc (y-x)
  have hscale : 0 ≤ γ*δ := mul_nonneg hγ hδ
  rw [show γ*(cycleDistFromOrigin (x-l)*δ)-γ*(cycleDistFromOrigin (y-l)*δ) =
    (γ*δ)*((cycleDistFromOrigin (x-l):ℝ)-cycleDistFromOrigin (y-l)) by ring,abs_mul,abs_of_nonneg hscale]
  constructor
  · calc
      _ ≤ (γ*δ)*((y-x).val : ℝ) := mul_le_mul_of_nonneg_left (hab.trans (by exact_mod_cast hu.1)) hscale
      _ = _ := by ring
  · calc
      _ ≤ (γ*δ)*((M-(y-x).val : ℕ):ℝ) := mul_le_mul_of_nonneg_left (hab.trans (by exact_mod_cast hu.2)) hscale
      _ = _ := by ring

#print axioms cycleWeightDifference_le_arcs
end SignedTFIM
