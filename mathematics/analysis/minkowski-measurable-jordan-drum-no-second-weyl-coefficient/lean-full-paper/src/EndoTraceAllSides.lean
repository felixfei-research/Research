import EndoTraceInterpolation
open Set MeasureTheory
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1000000

theorem endo_rect_trace_horizontal_interpolated {a b ε : ℝ} (ha : 0<a) (hb : 0<b) (hε : 0<ε)
    (f df : ℝ×ℝ→ℝ) (hc : Continuous f) (hdc : Continuous df)
    (hd : ∀ x y, HasDerivAt (fun t => f (x,t)) (df (x,y)) y)
    (e : ℝ) (he : e=0 ∨ e=b) :
    (∫ x in Icc (0:ℝ) a,(f (x,e))^2) ≤
      (b⁻¹+ε⁻¹)*(∫ z,(f z)^2 ∂endoRectVolume a b) +
       ε*(∫ z,(df z)^2 ∂endoRectVolume a b) := by
  have H := endo_rect_trace_vertical_interpolated hb ha hε
    (f ∘ Prod.swap) (df ∘ Prod.swap) (hc.comp continuous_swap) (hdc.comp continuous_swap)
    (fun x y => hd y x) e he
  change (∫ x in Icc (0:ℝ) a,(f (x,e))^2) ≤
      (b⁻¹+ε⁻¹)*(∫ z,(f z.swap)^2 ∂endoRectVolume b a) +
       ε*(∫ z,(df z.swap)^2 ∂endoRectVolume b a) at H
  unfold endoRectVolume at H ⊢
  rw [integral_prod_swap (fun z : ℝ×ℝ => (f z)^2),
      integral_prod_swap (fun z : ℝ×ℝ => (df z)^2)] at H
  exact H

theorem endo_rect_actual_dx {f : ℝ×ℝ→ℝ} (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    HasDerivAt (fun t => f (t,y)) (fderiv ℝ f (x,y) (1,0)) x := by
  have H := (hf.differentiable (by norm_num)).differentiableAt (x := (x,y)) |>.hasFDerivAt
  have hxy : HasDerivAt (fun t : ℝ => (t,y)) (1,0) x := by
    simpa using (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact H.comp_hasDerivAt x hxy

theorem endo_rect_actual_dy {f : ℝ×ℝ→ℝ} (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    HasDerivAt (fun t => f (x,t)) (fderiv ℝ f (x,y) (0,1)) y := by
  have H := (hf.differentiable (by norm_num)).differentiableAt (x := (x,y)) |>.hasFDerivAt
  have hxy : HasDerivAt (fun t : ℝ => (x,t)) (0,1) y := by
    simpa using (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact H.comp_hasDerivAt y hxy

theorem endo_rect_actual_partial_cont {f : ℝ×ℝ→ℝ} (hf : ContDiff ℝ 1 f) (v : ℝ×ℝ) :
    Continuous (fun z => fderiv ℝ f z v) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

#print axioms endo_rect_trace_horizontal_interpolated
#print axioms endo_rect_actual_dx
#print axioms endo_rect_actual_dy
#print axioms endo_rect_actual_partial_cont
end EndoConnected
