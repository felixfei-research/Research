import RobinGraphPairMap
import RobinScaleTraceMap
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
def scaleTraceGraph (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim)
    (u : TraceGraph K) : TraceGraph (scaledCentered K a ha) :=
  WithLp.toLp 2 (scaleBulkGraph K.region a ha (tracePhysical K u),scaleTracePull K a ha hd (traceValueMap K u))

theorem scaleTraceGraph_continuous (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim) :
    Continuous (scaleTraceGraph K a ha hd) :=
  (graphPairMap ((scaleBulkGraph K.region a ha).comp (tracePhysical K))
    ((scaleTracePull K a ha hd).comp (traceValueMap K))).continuous
#print axioms scaleTraceGraph_continuous
end RobinFull
