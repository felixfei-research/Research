import GWDyadicEntropy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Floor.Semiring

open scoped BigOperators ENNReal
open Filter MeasureTheory Set
noncomputable section
namespace GWCover

def entropyIntegrand (N : ℝ→ℝ) (u : ℝ) : ℝ :=
  Real.sqrt (Real.log (1+N (u^2)))

def logSlope : ℝ := 2*Real.log 32/Real.log 4

theorem logSlope_nonneg : 0≤logSlope := by
  unfold logSlope
  exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (Real.log_nonneg (by norm_num))

theorem entropy_integrand_bound (N : ℝ→ℝ) (hN0 : ∀ v,0≤N v) (hN : Antitone N)
    (Z : ℝ) (hZ : 0≤ Z)
    (hscale : ∀ j : ℕ, N ((1/4:ℝ)^j)≤32^j*Z)
    (u : ℝ) (hu : 0<u) (hu1 : u≤1) :
    entropyIntegrand N u ≤ Real.log 32+1+Real.log (1+Z) + logSlope*(-Real.log u) := by
  have hL : 0<Real.log 4 := Real.log_pos (by norm_num)
  have huLog : Real.log u≤0 := Real.log_nonpos hu.le hu1
  let v := -2*Real.log u/Real.log 4
  have hv : 0≤v := div_nonneg (by linarith) hL.le
  let j := ⌈v⌉₊
  have hj : v≤(j:ℝ) := Nat.le_ceil _
  have hsj : (1/4:ℝ)^j≤u^2 := by
    rw [show (1/4:ℝ) = Real.exp (-Real.log 4) by
      rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num,←Real.exp_nat_mul]
    rw [←Real.exp_log (show 0<u^2 by positivity)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow]
    norm_num
    have he := (div_le_iff₀ hL).mp hj
    change -2*Real.log u ≤ (j:ℝ)*Real.log 4 at he
    linarith
  have hcmp : N (u^2)≤32^j*Z := (hN hsj).trans (hscale j)
  have hs := log_cover_le (hN0 (u^2)) hZ j hcmp
  have hce : (j:ℝ)≤v+1 := (Nat.ceil_lt_add_one hv).le
  have hp := mul_le_mul_of_nonneg_right hce (Real.log_nonneg (by norm_num : 1≤(32:ℝ)))
  change entropyIntegrand N u ≤ _
  apply hs.trans
  unfold logEnvelope logSlope
  dsimp [v] at hp
  calc
    _ ≤ (-2*Real.log u/Real.log 4+1)*Real.log 32+1+Real.log (1+Z) := by linarith
    _ = _ := by ring

theorem entropy_integral_small_scales (N : ℝ→ℝ) (hN0 : ∀ v,0≤N v) (hN : Antitone N)
    (Z : ℝ) (hZ : 0≤ Z)
    (hscale : ∀ j : ℕ, N ((1/4:ℝ)^j)≤32^j*Z)
    (hi : IntervalIntegrable (entropyIntegrand N) volume 0 1) :
    (∫ u in (0:ℝ)..1, entropyIntegrand N u) ≤
      Real.log 32+1+Real.log (1+Z)+logSlope := by
  let c := Real.log 32+1+Real.log (1+Z)
  have hL : IntervalIntegrable (fun u=>logSlope * (-Real.log u)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1)).neg.const_mul logSlope
  have hC : IntervalIntegrable (fun _=>c) volume 0 1 := intervalIntegrable_const
  have he : (∫ u in (0:ℝ)..1, (c+logSlope*(-Real.log u))) = c+logSlope := by
    rw [intervalIntegral.integral_add hC hL, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, integral_log]
    simp
  rw [←he]
  exact intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hi (hC.add hL)
    (fun u hu=>entropy_integrand_bound N hN0 hN Z hZ hscale u hu.1 hu.2.le)

#print axioms entropy_integral_small_scales
end GWCover
