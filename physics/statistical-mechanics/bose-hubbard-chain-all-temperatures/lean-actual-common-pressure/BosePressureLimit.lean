import BoseActualTransferPairing
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Set Filter
open scoped ENNReal Topology Real InnerProductSpace
namespace BoseTransfer
noncomputable section

lemma normalized_pressure_from_positive_perron {β r c : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (hc : 0 < c) (Z : ℕ → ℝ)
    (hZ : Tendsto (fun n => Z n/r^n) atTop (𝓝 c)) :
    Tendsto (fun n => Real.log (Z n)/(β*(n:ℝ))) atTop (𝓝 (Real.log r/β)) := by
  have hlog := (Real.continuousAt_log hc.ne').tendsto.comp hZ
  have hvan : Tendsto (fun n : ℕ => 1/(β*(n:ℝ))) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).const_mul_atTop hβ)
  have ht := (hlog.mul hvan).const_add (Real.log r/β)
  simp only [mul_zero,add_zero] at ht
  apply Tendsto.congr' _ ht
  filter_upwards [hZ.eventually_const_lt (show (0:ℝ)<c from hc),
      eventually_ge_atTop (1:ℕ)] with n hn hn1
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hn1)
  have hZ0 : 0 < Z n := (div_pos_iff_of_pos_right (pow_pos hr _)).mp hn
  change Real.log r / β + Real.log (Z n / r^n) * (1/(β*(n:ℝ))) =
    Real.log (Z n)/(β*(n:ℝ))
  rw [Real.log_div hZ0.ne' (pow_ne_zero _ hr.ne'),Real.log_pow]
  field_simp [hβ.ne',hn0] <;> ring

end
end BoseTransfer
