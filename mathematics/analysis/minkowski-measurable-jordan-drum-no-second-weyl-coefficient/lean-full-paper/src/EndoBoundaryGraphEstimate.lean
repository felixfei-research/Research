import EndoActualBoundaryMeasure
import Mathlib.MeasureTheory.Function.L2Space
open Set MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1000000

theorem endo_actual_boundary_estimate {a b ε : ℝ} (ha : 0<a) (hb : 0<b) (hε : 0<ε)
    {f : ℝ×ℝ→ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ z,(f z)^2 ∂endoBoundaryVolume a b) ≤
       (2*a⁻¹+2*b⁻¹+4*ε⁻¹)*(∫ z,(f z)^2 ∂endoRectVolume a b) +
       2*ε*((∫ z,(fderiv ℝ f z (1,0))^2 ∂endoRectVolume a b)+
         (∫ z,(fderiv ℝ f z (0,1))^2 ∂endoRectVolume a b)) := by
  rw [endo_boundary_integral (hf.continuous.pow 2)]
  have X0 := endo_rect_trace_vertical_interpolated ha hb hε f
      (fun z => fderiv ℝ f z (1,0)) hf.continuous (endo_rect_actual_partial_cont hf _) (endo_rect_actual_dx hf) 0 (Or.inl rfl)
  have X1 := endo_rect_trace_vertical_interpolated ha hb hε f
      (fun z => fderiv ℝ f z (1,0)) hf.continuous (endo_rect_actual_partial_cont hf _) (endo_rect_actual_dx hf) a (Or.inr rfl)
  have Y0 := endo_rect_trace_horizontal_interpolated ha hb hε f
      (fun z => fderiv ℝ f z (0,1)) hf.continuous (endo_rect_actual_partial_cont hf _) (endo_rect_actual_dy hf) 0 (Or.inl rfl)
  have Y1 := endo_rect_trace_horizontal_interpolated ha hb hε f
      (fun z => fderiv ℝ f z (0,1)) hf.continuous (endo_rect_actual_partial_cont hf _) (endo_rect_actual_dy hf) b (Or.inr rfl)
  nlinarith only [X0,X1,Y0,Y1]

theorem endo_rect_cont_memLp {a b : ℝ} {f : ℝ×ℝ→ℝ} (hc : Continuous f) :
    MemLp f 2 (endoRectVolume a b) :=
  (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 (endo_rect_cont_integrable (hc.pow 2))

theorem endo_boundary_cont_memLp {a b : ℝ} {f : ℝ×ℝ→ℝ} (hc : Continuous f) :
    MemLp f 2 (endoBoundaryVolume a b) :=
  (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 (endo_boundary_cont_integrable (hc.pow 2))

theorem endo_memLp_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α→ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ z,(f z)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  simp [pow_two]

#print axioms endo_actual_boundary_estimate
#print axioms endo_rect_cont_memLp
#print axioms endo_boundary_cont_memLp
#print axioms endo_memLp_norm_sq
end EndoConnected
