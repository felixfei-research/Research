import AABArrivalIntensity
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

theorem genuine_time_compensator_rectangle (e : E) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hs : s < 1) (C : Set (E → ℝ)) (hC : MeasurableSet[arrivalPast E t] C) :
    genuineArrival E (C ∩ {u | t < u e ∧ u e ≤ s}) =
      ∫⁻ u, (∫⁻ a in Ioc t s, (C ∩ {v : E → ℝ | a < v e}).indicator
        (fun _ => (ENNReal.ofReal (1-a))⁻¹) u) ∂genuineArrival E := by
  let m := genuineArrival E
  let f (u : E → ℝ) (a : ℝ) := (C ∩ {v : E → ℝ | a < v e}).indicator
        (fun _ => (ENNReal.ofReal (1-a))⁻¹) u
  have hC' : MeasurableSet C := arrivalPast_le t C hC
  have hf : Measurable (Function.uncurry f) := by
    let D : Set ((E → ℝ) × ℝ) := {z | z.1 ∈ C ∧ z.2 < z.1 e}
    have hd : MeasurableSet D := (hC'.preimage measurable_fst).inter
      (measurableSet_lt measurable_snd ((measurable_pi_apply e).comp measurable_fst))
    have he : Function.uncurry f = D.indicator (fun z => (ENNReal.ofReal (1-z.2))⁻¹) := by
      funext z
      by_cases h : z.1 ∈ C ∧ z.2 < z.1 e <;> simp [f,D,h,Function.uncurry]
    rw [he]
    exact (((measurable_const.sub measurable_snd).ennreal_ofReal).inv).indicator hd
  change m (C ∩ {u | t < u e ∧ u e ≤ s}) = ∫⁻ u, (∫⁻ a in Ioc t s, f u a) ∂m
  rw [lintegral_lintegral_swap hf.aemeasurable]
  have ht1 := hts.trans_lt hs
  have hc (a : ℝ) (ha : a ∈ Ioc t s) :
      (∫⁻ u, f u a ∂m) = (ENNReal.ofReal (1-t))⁻¹ * m (C ∩ {u | t < u e}) := by
    have hpos : ENNReal.ofReal (1-a) ≠ 0 := (ENNReal.ofReal_pos.mpr
      (sub_pos.mpr (ha.2.trans_lt hs))).ne'
    have hS : MeasurableSet (C ∩ {u : E → ℝ | a < u e}) :=
      hC'.inter (measurableSet_lt measurable_const (measurable_pi_apply e))
    rw [show (fun u => f u a) = _ from rfl,lintegral_indicator_const hS,actual_natural_past_survival e ht ha.1.le ht1 C hC]
    rw [div_eq_mul_inv,← mul_assoc,← mul_assoc,
      ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top,one_mul]
  have he : (∫⁻ a in Ioc t s, ∫⁻ u, f u a ∂m) =
      (ENNReal.ofReal (1-t))⁻¹ * m (C ∩ {u | t < u e}) * ENNReal.ofReal (s-t) := by
    calc
      _ = ∫⁻ a in Ioc t s, (ENNReal.ofReal (1-t))⁻¹ * m (C ∩ {u | t < u e}) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
        exact hc a ha
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc]
  rw [he]
  have hh := actual_interval_arrival_past e ht hts hs.le ht1 C hC
  change m.real (C ∩ {u | t < u e ∧ u e ≤ s}) =
    ((s-t)/(1-t)) * m.real (C ∩ {u | t < u e}) at hh
  have hj := congrArg ENNReal.ofReal hh
  simp only [Measure.real] at hj
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_mul
    (div_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr ht1.le)),
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_div_of_pos (sub_pos.mpr ht1)] at hj
  rw [hj,div_eq_mul_inv]
  ac_rfl

#print axioms genuine_time_compensator_rectangle
end AABFluid
