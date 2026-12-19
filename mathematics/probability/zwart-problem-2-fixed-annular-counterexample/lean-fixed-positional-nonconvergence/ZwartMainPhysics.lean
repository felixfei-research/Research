import ZwartPureStationary
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction
namespace ZwartFixed
noncomputable section

def serviceTail (α x : ℝ) := (1+x)^(-α)
def queueScale (α : ℝ) (n : ℕ) := (n:ℝ)^(1-α⁻¹)
def arrivalRate (α d m : ℝ) (n : ℕ) := (1-d/queueScale α n)/m
def separatingExponent (α : ℝ) := ((α-1)/2+(α-1)/α)/2

lemma exponent_window {α : ℝ} (ha : 1<α) (h₂ : α<2) :
    (α-1)/2<separatingExponent α ∧ separatingExponent α<(α-1)/α := by
  have hα : 0<α := by linarith
  have h := (lt_div_iff₀ hα).mpr
      (show (α-1)/2*α<α-1 from by nlinarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr h₂)])
  unfold separatingExponent
  exact ⟨by linarith,by linarith⟩

theorem queueScale_printed (α : ℝ) {n : ℕ} (hn : 0<n) :
    queueScale α n = (n:ℝ)/(n:ℝ)^(1/α) := by
  unfold queueScale
  rw [Real.rpow_sub (by exact_mod_cast hn),Real.rpow_one,one_div]

theorem scale_diverges {α : ℝ} (ha : 1<α) : Tendsto (queueScale α) atTop atTop := by
  have hα : 0<α := by linarith
  have hp : 0<1-α⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  exact (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop

theorem printed_rate_admissible {α d m : ℝ} (hα : 1<α) (hd : 0<d) (hm : 0<m) :
    ∀ᶠ n : ℕ in atTop, 0<arrivalRate α d m n ∧
      arrivalRate α d m n*m = 1-d/queueScale α n ∧ arrivalRate α d m n*m<1 := by
  filter_upwards [scale_diverges hα (eventually_gt_atTop d)] with n hn
  have hR : 0<queueScale α n := hd.trans hn
  have hδ : d/queueScale α n<1 := (div_lt_iff₀ hR).mpr (by simpa using hn)
  have hr : 0<1-d/queueScale α n := sub_pos.mpr hδ
  unfold arrivalRate
  rw [div_mul_cancel₀ _ hm.ne']
  exact ⟨div_pos hr hm,rfl,sub_lt_self _ (div_pos hd hR)⟩

theorem roughness_from_hit_conditioning {Exc : Type*} [MeasurableSpace Exc]
    (ν : Measure Exc) (hit A E : Set Exc) (hA : MeasurableSet A)
    (hPositive : 0<((ν hit)⁻¹ • ν.restrict hit) A)
    (hAphys : A∩hit⊆E) : 0<ν E := by
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hA] at hPositive
  exact (pos_of_mul_pos_right hPositive (zero_le _)).trans_le (measure_mono hAphys)

variable {Ω PE LE W : Type*} [MeasurableSpace Ω] [MeasurableSpace PE] [MeasurableSpace LE]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W]
    [HasOuterApproxClosed W]

structure PureQueueWindowInputs (p : PureWindowData W Ω PE) (F : W→ᵇ ℝ)
    (S : ℕ→ℝ) (E : ℕ→ℝ→ℝ) : Prop where
  τ_nonneg : 0≤p.τ
  duration_measurable : Measurable p.duration
  excursion_window_measurable : Measurable p.excursionWindow
  limit_window_measurable : Measurable p.limitWindow
  mean_nonzero : meanDuration p.excursions p.duration ≠ 0
  mean_finite : meanDuration p.excursions p.duration ≠ ⊤
  empty_measurable : ∀ n, Measurable (E n)
  empty_bounded : ∀ n t, |E n t|≤‖F‖
  stationary_bounded : ∀ n, |S n|≤‖F‖
  reset : LateReset S E
  pure_fclt : ∀ t≥0, Tendsto (fun n=>E n t) atTop (𝓝 (∫ ω,limit_observation p F t ω ∂p.limitingLaw))
  blocks : ∀ᵐ ω ∂p.limitingLaw, Nonempty
    (ExcursionBlocks (limit_observation p F) ω (meanDuration p.excursions p.duration).toReal
      (pure_reward p F) ‖F‖)

theorem pure_queue_window_limit (p : PureWindowData W Ω PE) [SFinite p.excursions]
    (F : W→ᵇ ℝ) (S : ℕ→ℝ) (E : ℕ→ℝ→ℝ) (h : PureQueueWindowInputs p F S E) :
    Tendsto S atTop (𝓝 (∫ w,F w ∂rootLaw p.excursions p.duration p.τ p.excursionWindow)) :=
  stationary_pure_window_limit p h.τ_nonneg h.duration_measurable h.excursion_window_measurable
    h.limit_window_measurable h.mean_nonzero h.mean_finite F S E h.empty_measurable h.empty_bounded
    h.stationary_bounded h.reset h.pure_fclt h.blocks
end
end ZwartFixed
