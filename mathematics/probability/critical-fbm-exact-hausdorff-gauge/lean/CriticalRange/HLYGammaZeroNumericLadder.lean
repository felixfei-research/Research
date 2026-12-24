import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Numeric-only gamma-zero ladder. The numerical declaration block is
copied byte for byte from lines 19–128 of the original HLY ladder. This
separate namespace does not define its weighted-generation theorem or
any replacement for the original Haar/shell-log module. -/

namespace CriticalRange
namespace HLYGammaZeroNumeric
noncomputable section

def hlyGammaZeroRelative (p k : ℕ) : ℝ := (2 : ℝ) ^ k / (2 : ℝ) ^ p

def hlyGammaZeroScale (L β c : ℝ) (p k : ℕ) : ℝ :=
  Real.exp (-(β + c * hlyGammaZeroRelative p k) * L)

theorem hly_gamma_zero_scale_pos (L β c : ℝ) (p k : ℕ) :
    0 < hlyGammaZeroScale L β c p k := Real.exp_pos _

private theorem hly_gamma_one_le_two_pow (k : ℕ) : (1 : ℝ) ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      linarith

private theorem hly_gamma_two_pow_mono : Monotone (fun k : ℕ => (2 : ℝ) ^ k) := by
  refine monotone_nat_of_le_succ (fun k => ?_)
  change (2 : ℝ) ^ k ≤ 2 ^ (k + 1)
  rw [pow_succ]
  linarith [hly_gamma_one_le_two_pow k]

private theorem hly_gamma_relative_pos (p k : ℕ) : 0 < hlyGammaZeroRelative p k := by
  exact div_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)

private theorem hly_gamma_relative_succ (p k : ℕ) :
    hlyGammaZeroRelative p (k + 1) = 2 * hlyGammaZeroRelative p k := by
  unfold hlyGammaZeroRelative
  rw [pow_succ]
  ring

theorem hly_gamma_zero_scale_le_outer {L β c : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c) (p k : ℕ) :
    hlyGammaZeroScale L β c p k ≤ Real.exp (-β * L) := by
  unfold hlyGammaZeroScale
  apply Real.exp_le_exp.2
  apply mul_le_mul_of_nonneg_right _ hL
  have h := mul_nonneg hc (hly_gamma_relative_pos p k).le
  linarith

theorem hly_gamma_zero_scale_inc_floor {L β c H : ℝ}
    (hL : 0 ≤ L) (hc : 0 ≤ c) (hH : 0 ≤ H) (hBound : H * (β + c) ≤ 1)
    {p k : ℕ} (hk : k ≤ p) :
    Real.exp (-L) ≤ hlyGammaZeroScale L β c p k ^ H := by
  have hpow : (0 : ℝ) < 2 ^ p := pow_pos (by norm_num) _
  have hw : hlyGammaZeroRelative p k ≤ 1 := by
    unfold hlyGammaZeroRelative
    exact (div_le_iff₀ hpow).2 (by simpa only [one_mul] using hly_gamma_two_pow_mono hk)
  have hcW := mul_le_mul_of_nonneg_left hw hc
  have hB : β + c * hlyGammaZeroRelative p k ≤ β + c := by linarith
  have hh : H * (β + c * hlyGammaZeroRelative p k) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hB hH).trans hBound
  unfold hlyGammaZeroScale
  rw [← Real.exp_mul, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hh hL]

theorem hly_gamma_zero_scale_log_ratio (L β c : ℝ) (p k : ℕ) :
    Real.log (hlyGammaZeroScale L β c p (k + 1) / hlyGammaZeroScale L β c p k) =
      -(c * hlyGammaZeroRelative p k * L) := by
  rw [Real.log_div (hly_gamma_zero_scale_pos L β c p (k + 1)).ne'
    (hly_gamma_zero_scale_pos L β c p k).ne']
  simp only [hlyGammaZeroScale, Real.log_exp, hly_gamma_relative_succ]
  ring

theorem hly_gamma_zero_scale_shell_log (L β c : ℝ) (p k : ℕ) :
    Real.log ((hlyGammaZeroScale L β c p k / 4) / hlyGammaZeroScale L β c p (k + 1)) =
      c * hlyGammaZeroRelative p k * L - Real.log 4 := by
  have h := hly_gamma_zero_scale_pos L β c p k
  have h' := hly_gamma_zero_scale_pos L β c p (k + 1)
  rw [Real.log_div (div_pos h (by norm_num)).ne' h'.ne', Real.log_div h.ne' (by norm_num)]
  simp only [hlyGammaZeroScale, Real.log_exp, hly_gamma_relative_succ]
  ring

theorem hly_gamma_zero_shell_ladder {L β c : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c)
    (p k : ℕ) (hsmall : 2 * Real.log 8 ≤ c * L / (2 : ℝ) ^ p) :
    hlyGammaZeroScale L β c p (k + 1) ≤ hlyGammaZeroScale L β c p k / 8 ∧
      (c / 2) * hlyGammaZeroRelative p k * L ≤
        Real.log ((hlyGammaZeroScale L β c p k / 4) / hlyGammaZeroScale L β c p (k + 1)) := by
  let t := c * hlyGammaZeroRelative p k * L
  have hpow : (0 : ℝ) < 2 ^ p := pow_pos (by norm_num) _
  have hcL : 0 ≤ c * L / (2 : ℝ) ^ p := div_nonneg (mul_nonneg hc hL) hpow.le
  have hk : 1 ≤ (2 : ℝ) ^ k := hly_gamma_one_le_two_pow k
  have ht : 2 * Real.log 8 ≤ t := calc
    _ ≤ c * L / (2 : ℝ) ^ p := hsmall
    _ ≤ (2 : ℝ) ^ k * (c * L / (2 : ℝ) ^ p) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hk hcL
    _ = t := by dsimp [t, hlyGammaZeroRelative]; ring
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hlog48 : Real.log 4 ≤ Real.log 8 :=
    (Real.log_lt_log (by norm_num) (by norm_num : (4 : ℝ) < 8)).le
  have ht8 : -t ≤ -Real.log 8 := by linarith
  let s := hlyGammaZeroScale L β c p k
  let s' := hlyGammaZeroScale L β c p (k + 1)
  have hs : 0 < s := hly_gamma_zero_scale_pos L β c p k
  have hs' : 0 < s' := hly_gamma_zero_scale_pos L β c p (k + 1)
  have hq : s' / s = Real.exp (-t) := by
    calc
      s' / s = Real.exp (Real.log (s' / s)) := (Real.exp_log (div_pos hs' hs)).symm
      _ = _ := congrArg Real.exp (hly_gamma_zero_scale_log_ratio L β c p k)
  constructor
  · change s' ≤ s / 8
    calc
      s' = (s' / s) * s := (div_mul_cancel₀ s' hs.ne').symm
      _ = Real.exp (-t) * s := by rw [hq]
      _ ≤ Real.exp (-Real.log 8) * s :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ht8) hs.le
      _ = s / 8 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8)]; ring
  · rw [hly_gamma_zero_scale_shell_log]
    change (c / 2) * hlyGammaZeroRelative p k * L ≤ t - Real.log 4
    calc
      _ = t / 2 := by dsimp [t]; ring
      _ ≤ _ := by linarith

end
end HLYGammaZeroNumeric
end CriticalRange
