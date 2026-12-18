import XYComparableCell
import Mathlib.Data.Nat.Log
open Set Finset
noncomputable section
namespace MarginalXY

def dyadic (r : ℝ) : ℕ := Nat.log 2 ⌊r⌋₊

lemma dyadic_mono : Monotone dyadic := fun _ _ h => Nat.log_mono_right (Nat.floor_mono h)

lemma dyadic_contains {r : ℝ} (hr : 1 ≤ r) :
    (2:ℝ)^dyadic r ≤ r ∧ r < (2:ℝ)^(dyadic r+1) := by
  have hf1 : 1 ≤ ⌊r⌋₊ := by
    rw [Nat.le_floor_iff (by linarith : 0 ≤ r)]
    simpa using hr
  have hf0 : ⌊r⌋₊ ≠ 0 := by omega
  constructor
  · apply le_trans _ (Nat.floor_le (by linarith : 0 ≤ r))
    exact_mod_cast Nat.pow_log_le_self 2 hf0
  · have h := (Nat.floor_lt (by linarith : 0 ≤ r)).1
      (Nat.lt_pow_succ_log_self (show 1 < (2:ℕ) by decide) ⌊r⌋₊)
    exact_mod_cast h

lemma dyadic_gap_range {r s δ : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hgap : dyadic r + 2 ≤ dyadic s) (hδ : s-r ≤ δ) :
    (2:ℝ)^(dyadic s-1) ≤ δ := by
  have hru := (dyadic_contains hr).2
  have hsl := (dyadic_contains hs).1
  have hh : dyadic r+1 ≤ dyadic s-1 := by omega
  have hpow := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hh
  have he : (2:ℝ)^dyadic s = (2:ℝ)^(dyadic s-1)*2 := by
    rw [← pow_succ, show dyadic s-1+1=dyadic s by omega]
  linarith

lemma dyadic_near_displacement {r s δ : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hnear : dyadic s ≤ dyadic r+1) (hδ : 1 ≤ δ) (h : δ ≤ r+s) :
    dyadic δ ≤ dyadic r+2 := by
  have hr' := (dyadic_contains hr).2
  have hs' := (dyadic_contains hs).2
  have hh : (2:ℝ)^(dyadic s+1) ≤ (2:ℝ)^(dyadic r+2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hup : δ < (2:ℝ)^(dyadic r+3) := by
    have h1 : (2:ℝ)^(dyadic r+2) = (2:ℝ)^(dyadic r+1)*2 := pow_succ _ _
    have h2 : (2:ℝ)^(dyadic r+3) = (2:ℝ)^(dyadic r+2)*2 := pow_succ _ _
    linarith
  by_contra hcontra
  have hlow : (2:ℝ)^(dyadic r+3) ≤ (2:ℝ)^dyadic δ := pow_le_pow_right₀ (by norm_num) (by omega)
  exact (not_lt_of_ge (hlow.trans (dyadic_contains hδ).1)) hup

#print axioms dyadic_contains
#print axioms dyadic_gap_range
#print axioms dyadic_near_displacement
end MarginalXY
