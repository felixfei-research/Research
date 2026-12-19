import SloshingHeight
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter
open scoped Topology
namespace SloshingContact
set_option maxHeartbeats 1000000


noncomputable def scaledKernel (β s : ℝ) : ℝ := s ^ β / (s + 1)^2

theorem scaledKernel_integrable {β : ℝ} (hlo : -1 < β) (hhi : β < 1) :
    Integrable (scaledKernel β) heightMeasure := by
  have hm : Measurable (scaledKernel β) := by
    unfold scaledKernel
    exact (measurable_id.pow_const (β : ℝ)).div ((measurable_id.add_const (1:ℝ)).pow_const (2:ℕ))
  unfold heightMeasure
  rw [← IntegrableOn]
  have hu : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    apply Set.ext
    intro t
    change (0<t) ↔ (0<t ∧ t≤1) ∨ 1<t
    constructor
    · intro ht
      rcases le_or_gt t (1:ℝ) with h|h
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr h
    · rintro (h|h)
      · exact h.1
      · linarith
  rw [hu, integrableOn_union]
  constructor
  · have hh : IntegrableOn (fun t : ℝ => t ^ β) (Ioc 0 1) := by
      have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (t := (1:ℝ)) zero_lt_one).2 hlo
      simpa only [IntegrableOn, Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))] using h
    apply hh.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 := ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold scaledKernel; positivity)]
    unfold scaledKernel
    exact div_le_self (by positivity) (by nlinarith)
  · have hβ : β-2 < -1 := by linarith
    have hh := integrableOn_Ioi_rpow_of_lt hβ (zero_lt_one : (0:ℝ)<1)
    apply hh.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold scaledKernel; positivity)]
    unfold scaledKernel
    rw [Real.rpow_sub ht0, Real.rpow_ofNat]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

theorem physical_weight_bound (b : ℝ → ℝ) (hb : Measurable b)
    (β C r : ℝ) (hr : 0 < r) (hC : 0 ≤ C)
    (hlo : -1 < β) (hhi : β < 1)
    (hbb : ∀ t > 0, 0 ≤ b t ∧ b t ≤ C * t ^ β) :
    heightWeight b (-r) ≤ ((C / Real.pi) * ∫ s, scaledKernel β s ∂heightMeasure) * r ^ (β-1) := by
  let F := fun t : ℝ => (b t / Real.pi) / (t-(-r))^2
  let M := fun s : ℝ => (C/Real.pi)*r^(β-2) * scaledKernel β s
  have hM := (scaledKernel_integrable hlo hhi).const_mul ((C/Real.pi)*r^(β-2))
  have hu : ∀ t > 0, 0 ≤ F (r*t) ∧ F (r*t) ≤ M t := by
    intro t ht
    have hrt : 0 < r*t := mul_pos hr ht
    have h := hbb _ hrt
    dsimp [F, M, scaledKernel]
    have hbt := h.1
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ (C * (r*t)^β / Real.pi) / (r*t - -r)^2 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h.2 Real.pi_pos.le) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hr.le ht.le, Real.rpow_sub hr, Real.rpow_ofNat]
        have h₁ : t+1 ≠ 0 := by positivity
        have h₂ : r*t - -r ≠ 0 := by linarith
        field_simp [h₁,h₂,hr.ne',Real.pi_ne_zero]
        <;> ring
  have hm : Measurable fun t => F (r*t) := by dsimp [F]; fun_prop
  have he : ∀ᵐ t ∂heightMeasure, t ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  have hf : Integrable (fun t => F (r*t)) heightMeasure := by
    apply hM.mono' hm.aestronglyMeasurable
    filter_upwards [he] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hu t ht).1]
    exact (hu t ht).2
  have hc := integral_comp_mul_left_Ioi F 0 hr
  simp only [mul_zero, smul_eq_mul] at hc
  change (∫ t, F t ∂heightMeasure) ≤ _
  have hs := integral_mono_ae hf hM (he.mono fun t ht => (hu t ht).2)
  change (∫ t, F (r*t) ∂heightMeasure) ≤ ∫ t, M t ∂heightMeasure at hs
  change (∫ t, F (r*t) ∂heightMeasure) = r⁻¹ * (∫ t, F t ∂heightMeasure) at hc
  rw [hc, inv_mul_le_iff₀ hr] at hs
  dsimp [M] at hs
  rw [integral_const_mul] at hs
  convert hs using 1
  rw [show β-1 = (β-2)+1 by ring, Real.rpow_add hr, Real.rpow_one]
  ring

end SloshingContact
