import CriticalRange.OccupationJointLaw
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A factorial-moment to true occupation-joint Borel–Cantelli bridge.
We use a dyadic integer moment rather than the exponential power series.
The selected integer remains logarithmic. Exceptional probabilities and
their summability are proved from the quantitative full moment input,
not supplied. The weak maximal cutoff comparison and factorial moment
provider are deliberately independent of this result. -/

open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace CriticalRange
noncomputable section

def criticalTailMomentIndex (n : ℕ) : ℕ := Nat.log 2 (n+2) + 1

theorem critical_tail_moment_index_pos (n : ℕ) :
    0 < criticalTailMomentIndex n := by simp [criticalTailMomentIndex]

theorem critical_tail_moment_index_log_bound (n : ℕ) :
    (criticalTailMomentIndex n : ℝ) ≤ 2*Real.log (n+2)/Real.log 2 := by
  have h₂ : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hp : (2:ℝ)^(Nat.log 2 (n+2)) ≤ ((n+2:ℕ):ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n+2 ≠ 0 by positivity)
  have hlog := Real.log_le_log (show 0 < (2:ℝ)^Nat.log 2 (n+2) by positivity) hp
  rw [Real.log_pow,Nat.cast_add,Nat.cast_ofNat] at hlog
  have h1 : Real.log (2:ℝ) ≤ Real.log (n+2) :=
    Real.log_le_log (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg n))
  apply (le_div_iff₀ h₂).mpr
  simp only [criticalTailMomentIndex,Nat.cast_add,Nat.cast_one,add_mul]
  linarith

/-- A single true Markov step at a factorial moment, with no choice of
probability cutoff supplied. -/
theorem actual_factorial_moment_markov_four {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (F : Ω → ℝ≥0∞) (hF : Measurable F)
    (A : ℝ) (hA : 0<A) (m : ℕ) (hm : 0<m)
    (hI : (∫⁻ ω, (F ω)^m ∂Q) ≤ (m.factorial:ℝ≥0∞)*(ENNReal.ofReal A)^m) :
    Q {ω | ENNReal.ofReal (4*A*m) < F ω} ≤ ENNReal.ofReal ((1/4:ℝ)^m) := by
  let T : ℝ := 4*A*m
  have hp : 0<T := by dsimp only [T]; positivity
  have hmℝ : 0 < (m:ℝ) := by exact_mod_cast hm
  let B : ℝ≥0∞ := ENNReal.ofReal T
  have hBp : 0<B := ENNReal.ofReal_pos.mpr hp
  have hBt : B ≠ ∞ := ENNReal.ofReal_ne_top
  have hFpow : AEMeasurable (fun ω => (F ω)^m) Q := (hF.pow_const _).aemeasurable
  have hS : {ω | B < F ω} ⊆ {ω | B^m ≤ (F ω)^m} := by
    intro ω h
    exact pow_le_pow_left' (show B < F ω from h).le m
  have hfact : (m.factorial:ℝ≥0∞) ≤ (m:ℝ≥0∞)^m := by
    exact_mod_cast Nat.factorial_le_pow m
  have hratio : ((m:ℝ≥0∞)^m)*(ENNReal.ofReal A)^m / B^m =
      ENNReal.ofReal ((1/4:ℝ)^m) := by
    calc
      _ = ENNReal.ofReal (((m:ℝ)^m*A^m)/T^m) := by
        rw [ENNReal.ofReal_div_of_pos (pow_pos hp _),
          ENNReal.ofReal_mul (pow_nonneg hmℝ.le _),ENNReal.ofReal_pow hmℝ.le,
          ENNReal.ofReal_pow hA.le,ENNReal.ofReal_natCast,ENNReal.ofReal_pow hp.le]
      _ = _ := by
        congr 1
        rw [← mul_pow,← div_pow]
        have hq : (m:ℝ)*A/T = 1/4 := by
          dsimp only [T]
          field_simp [hA.ne',hmℝ.ne'] <;> ring
        rw [hq]
  calc
    _ ≤ Q {ω | B^m ≤ (F ω)^m} := measure_mono hS
    _ ≤ (∫⁻ ω, (F ω)^m ∂Q)/B^m :=
      meas_ge_le_lintegral_div hFpow (pow_ne_zero _ hBp.ne') (ENNReal.pow_ne_top hBt)
    _ ≤ (((m:ℝ≥0∞)^m)*(ENNReal.ofReal A)^m)/B^m :=
      ENNReal.div_le_div_right (hI.trans (mul_le_mul_right' hfact _)) _
    _ = _ := hratio

private theorem critical_tail_dyadic_majorant (n : ℕ) :
    (1/4:ℝ)^criticalTailMomentIndex n ≤ (((n+2:ℕ):ℝ)^2)⁻¹ := by
  let m := criticalTailMomentIndex n
  have h₂ : ((n+2:ℕ):ℝ) < (2:ℝ)^m := by
    exact_mod_cast Nat.lt_pow_succ_log_self (b:=2) (by decide) (n+2)
  have h4 : (((n+2:ℕ):ℝ)^2) ≤ (4:ℝ)^m := by
    calc
      _ ≤ ((2:ℝ)^m)^2 := pow_le_pow_left₀ (by positivity) h₂.le _
      _ = (2:ℝ)^m * (2:ℝ)^m := pow_two _
      _ = ((2:ℝ)*2)^m := (mul_pow _ _ _).symm
      _ = _ := by norm_num
  change (1/4:ℝ)^m ≤ _
  rw [div_pow,one_pow,one_div]
  exact (inv_le_inv₀ (by positivity) (by positivity)).2 h4

def criticalOccupationBad {Ω X : Type*}
    (A : ℕ → ℝ) (M : ℕ → Ω × X → ℝ≥0∞) (n : ℕ) : Set (Ω × X) :=
  {p | ENNReal.ofReal (4*A n*criticalTailMomentIndex n) < M n p}

/-- The summability is under the actual normalized occupation-joint law,
and disintegration converts it to pathwise occupation-a.e. eventual
bounds. The moment budget A may be the actual cutoff logarithm; no
exceptional probability hypothesis is smuggled in here. -/
theorem actual_occupation_factorial_moments_imply_eventual_cutoff
    {Ω T X : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace X]
    (P : Measure Ω) (ν : Measure T) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (x : Ω × T → X) (hx : Measurable x)
    (A : ℕ → ℝ) (hA : ∀ n, 0<A n)
    (M : ℕ → Ω × X → ℝ≥0∞) (hM : ∀ n, Measurable (M n))
    (hMoment : ∀ n m : ℕ, 0<m →
      (∫⁻ p, (M n p)^m ∂occupationJointLaw P ν x) ≤
        (m.factorial:ℝ≥0∞)*(ENNReal.ofReal (A n))^m) :
    ∀ᵐ ω ∂P, ∀ᵐ y ∂occupationOf ν x ω, ∀ᶠ n in atTop,
      M n (ω,y) ≤ ENNReal.ofReal (4*A n*criticalTailMomentIndex n) := by
  let Q := occupationJointLaw P ν x
  let bad := criticalOccupationBad A M
  have hbad (n : ℕ) : MeasurableSet (bad n) := measurableSet_lt measurable_const (hM n)
  have hp (n : ℕ) : Q (bad n) ≤ ENNReal.ofReal ((((n+2:ℕ):ℝ)^2)⁻¹) :=
    (actual_factorial_moment_markov_four Q (M n) (hM n) (A n) (hA n)
      (criticalTailMomentIndex n) (critical_tail_moment_index_pos n)
      (hMoment n _ (critical_tail_moment_index_pos n))).trans
      (ENNReal.ofReal_le_ofReal (critical_tail_dyadic_majorant n))
  let g (n : ℕ) : ℝ := (((n+2:ℕ):ℝ)^2)⁻¹
  have hg : Summable g := (summable_nat_add_iff 2).mpr
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2:ℕ)))
  have hg0 (n : ℕ) : 0≤g n := inv_nonneg.mpr (sq_nonneg _)
  have hfin : (∑' n, ENNReal.ofReal (g n)) < ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hg]
    exact ENNReal.ofReal_lt_top
  have hsum : (∑' n, Q (bad n)) ≠ ∞ :=
    ((ENNReal.tsum_le_tsum hp).trans_lt hfin).ne
  have hh := occupation_eventually_avoids_summable_bad P ν hx bad hbad hsum
  filter_upwards [hh] with ω hω
  filter_upwards [hω] with y hy
  filter_upwards [hy] with n hn
  exact le_of_not_gt hn

end
end CriticalRange
