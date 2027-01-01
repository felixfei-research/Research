import RobinScaleTraceGraphOps
import RobinScaleGenericSmoothPull
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 600000
theorem scale_trace_jet_surface (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim)
    {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    scaleTracePull K a ha hd (traceValueMap K (traceJet K f hf))=
      traceValueMap (scaledCentered K a ha) (traceJet (scaledCentered K a ha) (scaleSmoothFun a f) (scale_smooth_contDiff a hf)) := by
  let D := scaledCentered K a ha
  let g := scaleSmoothFun a f
  have hg : ContDiff ℝ 1 g := scale_smooth_contDiff a hf
  have h1 : MemLp f 2 (surfaceMeasure K) := surface_cont_memLp K hf.continuous
  have h2 : MemLp g 2 (surfaceMeasure D) := surface_cont_memLp D hg.continuous
  change scaleTracePull K a ha hd (h1.toLp f)=h2.toLp g
  exact measure_pull_toLp _ _ _ (measurable_const_smul _) (pow_nonneg ha.le _) (scale_surface_inverse_measure K a ha hd)
    h1 h2 (ae_of_all _ fun z=>rfl)

theorem scale_trace_jet (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim)
    {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    scaleTraceGraph K a ha hd (traceJet K f hf)=
      traceJet (scaledCentered K a ha) (scaleSmoothFun a f) (scale_smooth_contDiff a hf) :=
  trace_graph_ext (scaledCentered K a ha)
    ((scale_trace_graph_bulk K a ha hd (traceJet K f hf)).trans (scale_graph_smooth K.region a ha hf))
    ((scale_trace_graph_surface K a ha hd (traceJet K f hf)).trans (scale_trace_jet_surface K a ha hd hf))
#print axioms scale_trace_jet_surface
#print axioms scale_trace_jet
end RobinFull
