import ZwartRegenerativeExpectation
open Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction
namespace ZwartFixed
noncomputable section
variable {Ω Exc W : Type*} [MeasurableSpace Ω] [MeasurableSpace Exc]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W]

/-- Inputs from a single pure regime: physical FCLT for a fixed shifted
window, and the two ordinary SLLNs for its Poisson excursion blocks.
No limit of stationary expectations is an input. -/
structure PureWindowData (W : Type*) [TopologicalSpace W] (Ω : Type*) [MeasurableSpace Ω]
    (Exc : Type*) [MeasurableSpace Exc] where
  limitingLaw : Measure Ω
  probability : IsProbabilityMeasure limitingLaw
  limitWindow : ℝ×Ω→W
  excursions : Measure Exc
  duration : Exc→ℝ
  τ : ℝ
  excursionWindow : Exc×ℝ→W

def pure_reward (p : PureWindowData W Ω Exc) (F : W→ᵇ ℝ) :=
    ∫ e, ∫ s in Ico 0 (p.duration e-p.τ), F (p.excursionWindow (e,s)) ∂volume ∂p.excursions

def limit_observation (p : PureWindowData W Ω Exc) (F : W→ᵇ ℝ) :=
  fun t ω=>F (p.limitWindow (t,ω))

theorem stationary_pure_window_limit
    (p : PureWindowData W Ω Exc) [SFinite p.excursions]
    (hτ : 0≤p.τ) (hDur : Measurable p.duration) (hWin : Measurable p.excursionWindow)
    (hLim : Measurable p.limitWindow) (hD0 : meanDuration p.excursions p.duration≠0)
    (hDT : meanDuration p.excursions p.duration≠⊤)
    (F : W→ᵇ ℝ) (S : ℕ→ℝ) (E : ℕ→ℝ→ℝ)
    (hMeas : ∀ n, Measurable (E n))
    (hVal : ∀ n t, |E n t|≤‖F‖) (hStat : ∀ n, |S n|≤‖F‖)
    (hReset : LateReset S E)
    (hFclt : ∀ t≥0,Tendsto (fun n=>E n t) atTop (𝓝 (∫ ω,limit_observation p F t ω ∂p.limitingLaw)))
    (hBlocks : ∀ᵐ ω ∂p.limitingLaw, Nonempty
      (ExcursionBlocks (limit_observation p F) ω (meanDuration p.excursions p.duration).toReal
        (pure_reward p F) ‖F‖)) :
    Tendsto S atTop (𝓝 (∫ w,F w ∂rootLaw p.excursions p.duration p.τ p.excursionWindow)) := by
  letI := p.probability
  have hd : 0<(meanDuration p.excursions p.duration).toReal := ENNReal.toReal_pos hD0 hDT
  have hLong := regenerative_window_average p.limitingLaw (limit_observation p F)
    (F.continuous.measurable.comp hLim) (meanDuration p.excursions p.duration).toReal
    (pure_reward p F) ‖F‖ hd (norm_nonneg _) (fun t ω => by simpa [limit_observation,Real.norm_eq_abs] using F.norm_coe_le_norm (p.limitWindow (t,ω))) hBlocks
  rw [actual_reward_ratio p.excursions p.duration hDur p.τ hτ p.excursionWindow hWin hDT F]
  exact stationary_limit_from_window_averages S E (fun t=>∫ ω,limit_observation p F t ω ∂p.limitingLaw)
    (pure_reward p F/(meanDuration p.excursions p.duration).toReal) ‖F‖ (norm_nonneg _)
    hMeas hVal hStat hReset hFclt hLong
end
end ZwartFixed
