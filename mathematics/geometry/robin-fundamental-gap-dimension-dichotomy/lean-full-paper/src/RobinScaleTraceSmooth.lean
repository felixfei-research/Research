import RobinScaleTraceMap
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem scale_H1_smooth (K : Region dim) (a : ℝ) (ha : 0<a) {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    scaleH1 K a ha (H1SmoothValue K f hf)=
      H1SmoothValue (scaledRegion K a ha) (scaleSmoothFun a f) (scale_smooth_contDiff a hf) := by
  apply Subtype.ext
  exact scale_graph_smooth K a ha hf

theorem scale_trace_smooth_map (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim)
    {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    H1Trace (scaledCentered K a ha) (scaleH1 K.region a ha (H1SmoothValue K.region f hf)) =
      scaleTracePull K a ha hd (H1Trace K (H1SmoothValue K.region f hf)) := by
  let D := scaledCentered K a ha
  let u := H1SmoothValue K.region f hf
  let g := scaleSmoothFun a f
  have hg : ContDiff ℝ 1 g := scale_smooth_contDiff a hf
  have he : scaleH1 K.region a ha u=H1SmoothValue D.region g hg := scale_H1_smooth K.region a ha hf
  change H1Trace D (scaleH1 K.region a ha u)=scaleTracePull K a ha hd (H1Trace K u)
  rw [he]
  apply Lp.ext
  have h1 := H1_smooth_trace_ae K f hf
  have h2 := H1_smooth_trace_ae D g hg
  have hm := measure_pull_congr (surfaceMeasure K) (surfaceMeasure D)
    (fun z=>a⁻¹•z) (measurable_const_smul _) (scale_surface_inverse_measure K a ha hd) h1
  have h3 := scale_trace_pull_ae K a ha hd (H1Trace K u)
  filter_upwards [hm,h2,h3] with z hz h2z h3z
  exact h2z.trans (hz.symm.trans h3z.symm)
#print axioms scale_H1_smooth
#print axioms scale_trace_smooth_map
end RobinFull
