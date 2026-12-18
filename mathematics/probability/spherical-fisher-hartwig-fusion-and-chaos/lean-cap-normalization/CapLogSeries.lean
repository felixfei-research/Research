import CapTelescope
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
open Filter Real
open scoped Topology
noncomputable section
namespace SphericalCap

def gammaResidual (b : ℝ) (n : ℕ) : ℝ :=
  gammaLogCorrection b ((n:ℝ)+1) - (b*(b+1)/2)/((n:ℝ)+1)

theorem gammaResidual_abs_summable (b : ℝ) (hb : 0 ≤ b) (hb1 : b < 1) :
    Summable (fun n : ℕ => |gammaResidual b n|) := by
  apply (summable_nat_add_iff 1).1
  have hsum : Summable (fun n : ℕ => 5/((n:ℝ)+2)^2) := by
    have h₀ := (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (5:ℝ)
    have h := (summable_nat_add_iff 2).2 h₀
    simpa [Nat.cast_add, ← mul_div_assoc] using h
  refine hsum.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
  intro n
  simp only [gammaResidual, Nat.cast_succ, add_assoc]
  norm_num
  exact shiftedGammaResidual_bound b hb hb1 n

theorem gammaResidual_summable (b : ℝ) (hb : 0 ≤ b) (hb1 : b < 1) :
    Summable (gammaResidual b) := by
  apply Summable.of_norm
  simpa [Real.norm_eq_abs] using gammaResidual_abs_summable b hb hb1

theorem gammaResidual_scaled_zero (b : ℝ) (hb : 0 ≤ b) (hb1 : b < 1) :
    Tendsto (fun n : ℕ => (n:ℝ) * gammaResidual b n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => (5:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_ ht
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn'
  have he : gammaResidual b (1+k) = shiftedGammaResidual b k := by
    simp [gammaResidual, shiftedGammaResidual, Nat.cast_add]
    ring_nf
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), he]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [show 1+(k:ℝ)+1 = (k:ℝ)+2 by ring]
  calc
    (1+(k:ℝ)) * |shiftedGammaResidual b k| ≤ (1+(k:ℝ))*(5/((k:ℝ)+2)^2) :=
      mul_le_mul_of_nonneg_left (shiftedGammaResidual_bound b hb hb1 k) (by positivity)
    _ ≤ 5/((k:ℝ)+2) := by
      have hp : 0 < (k:ℝ)+2 := by positivity
      field_simp [hp.ne']
      linarith

#print axioms gammaResidual_abs_summable
#print axioms gammaResidual_scaled_zero
end SphericalCap
