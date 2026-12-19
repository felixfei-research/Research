import XuKineticIdentify
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set
open scoped ENNReal

namespace XuLargeN

def returnBox (z : ℝ × ℝ) : Prop :=
  |z.1| ≤ (1:ℝ)/32 ∧ |z.2| ≤ (1:ℝ)/32

noncomputable def blockEnd (δ : ℝ) (z : ℝ × ℝ) (w : ℝ → ℝ) : ℝ × ℝ :=
  (physicalPosition δ z.1 z.2 w 1, physicalVelocity δ z.2 w 1)

def blockGood (δ : ℝ) (z : ℝ × ℝ) (w : ℝ → ℝ) : Prop :=
  KineticBoxReturn (physicalPosition δ z.1 z.2 w) (physicalVelocity δ z.2 w)

theorem blockGood_end {δ : ℝ} {z : ℝ × ℝ} {w : ℝ → ℝ}
    (h : blockGood δ z w) : returnBox (blockEnd δ z w) := h.2

noncomputable def blockSurvival {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : Ω → ℝ → ℝ) (δ : ℝ) : ℕ → (ℝ × ℝ) → ℝ≥0∞
  | 0, _ => 1
  | n+1, z => ∫⁻ ω, ({ω | blockGood δ z (B ω)} : Set Ω).indicator
      (fun ω => blockSurvival μ B δ n (blockEnd δ z (B ω))) ω ∂μ

theorem blockSurvival_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : Ω → ℝ → ℝ) (δ : ℝ)
    (hB : ∀ ω, Continuous (B ω))
    (hCM : SymmetricBrownianShiftBound μ B) (hd : δ ∈ Icc (0:ℝ) 1)
    (hm : ∀ z : ℝ × ℝ, MeasurableSet {ω | blockGood δ z (B ω)})
    (p : ℝ≥0∞) (hp : p ≤ ENNReal.ofReal (Real.exp (-(25:ℝ)/2)) *
      μ {ω | SymmetricTube (B ω)}) :
    ∀ n z, returnBox z → p^n ≤ blockSurvival μ B δ n z := by
  classical
  intro n
  induction n with
  | zero => intro z hz; simp [blockSurvival]
  | succ n ih =>
    intro z hz
    have hmass : p ≤ μ {ω | blockGood δ z (B ω)} :=
      hp.trans (physical_brownian_box_return_lower μ B hB hCM hd hz.1 hz.2)
    calc
      p^(n+1) = p^n*p := pow_succ p n
      _ ≤ p^n * μ {ω | blockGood δ z (B ω)} := mul_le_mul_left' hmass _
      _ = ∫⁻ ω, ({ω | blockGood δ z (B ω)} : Set Ω).indicator (fun _ => p^n) ω ∂μ := by
        rw [lintegral_indicator (hm z), lintegral_const, Measure.restrict_apply_univ]
      _ ≤ blockSurvival μ B δ (n+1) z := by
        unfold blockSurvival
        apply lintegral_mono
        intro ω
        by_cases hω : blockGood δ z (B ω)
        · simpa [hω, Set.indicator] using ih (blockEnd δ z (B ω)) (blockGood_end hω)
        · simp [hω, Set.indicator]

end XuLargeN
