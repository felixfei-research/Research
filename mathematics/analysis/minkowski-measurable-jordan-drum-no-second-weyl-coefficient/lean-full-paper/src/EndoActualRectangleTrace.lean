import EndoActualIntervalTrace
import Mathlib.MeasureTheory.Integral.Prod
open Set MeasureTheory
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1000000

def endoRectVolume (a b : ℝ) : Measure (ℝ×ℝ) :=
  (volume.restrict (Icc 0 a)).prod (volume.restrict (Icc 0 b))

theorem endo_rect_cont_integrable {a b : ℝ} {f : ℝ×ℝ→ℝ} (hc : Continuous f) :
    Integrable f (endoRectVolume a b) := by
  rw [endoRectVolume, Measure.prod_restrict]
  exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem endo_rect_trace_vertical {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (f df : ℝ×ℝ→ℝ) (hc : Continuous f) (hdc : Continuous df)
    (hd : ∀ x y, HasDerivAt (fun t => f (t,y)) (df (x,y)) x)
    (e : ℝ) (he : e=0 ∨ e=a) :
    a*(∫ y in Icc (0:ℝ) b,(f (e,y))^2) ≤
      (∫ z,(f z)^2 ∂endoRectVolume a b) +
       2*a*(∫ z,|f z*df z| ∂endoRectVolume a b) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 a)
  let ν : Measure ℝ := volume.restrict (Icc 0 b)
  have HF : Integrable (fun z => (f z)^2) (μ.prod ν) := endo_rect_cont_integrable (hc.pow 2)
  have HD : Integrable (fun z => |f z*df z|) (μ.prod ν) := endo_rect_cont_integrable (hc.mul hdc).abs
  have HE : Integrable (fun y : ℝ => a*(f (e,y))^2) ν :=
    (show Continuous (fun y : ℝ => a*(f (e,y))^2) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  have HH : Integrable (fun y : ℝ => (∫ x,(f (x,y))^2 ∂μ)+2*a*(∫ x,|f (x,y)*df (x,y)| ∂μ)) ν :=
    HF.integral_prod_right.add (HD.integral_prod_right.const_mul _)
  have HM := integral_mono HE HH (fun y => by
    have h1 : Continuous (fun x : ℝ => f (x,y)) := by fun_prop
    have h2 : Continuous (fun x : ℝ => df (x,y)) := by fun_prop
    have H : a*(f (e,y))^2 ≤ (∫ x in (0:ℝ)..a,(f (x,y))^2)+2*a*(∫ x in (0:ℝ)..a,|f (x,y)*df (x,y)|) := by
      rcases he with rfl|rfl
      · exact actual_interval_trace_left ha _ _ h1 h2 (fun x => hd x y)
      · exact actual_interval_trace_right ha _ _ h1 h2 (fun x => hd x y)
    simpa only [intervalIntegral.integral_of_le ha.le, ← integral_Icc_eq_integral_Ioc, μ] using H)
  rw [integral_const_mul, integral_add HF.integral_prod_right (HD.integral_prod_right.const_mul _),
    integral_const_mul, ← integral_prod_symm _ HF, ← integral_prod_symm _ HD] at HM
  exact HM
#print axioms endo_rect_cont_integrable
#print axioms endo_rect_trace_vertical
end EndoConnected
