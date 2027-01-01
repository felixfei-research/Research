import RobinMollifyContinuous
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 600000
def zeroExtendLp (K : Region dim) (u : BulkL2 K.carrier) : Lp ℝ 2 (volume:Measure (Point dim)) :=
  (robin_indicator_memLp K (Lp.memLp u)).toLp (K.carrier.indicator u)
theorem zero_extend_ae (K : Region dim) (u : BulkL2 K.carrier) :
    (zeroExtendLp K u : Point dim→ℝ)=ᵐ[volume] K.carrier.indicator u :=
  (robin_indicator_memLp K (Lp.memLp u)).coeFn_toLp
theorem zero_extend_norm (K : Region dim) (u : BulkL2 K.carrier) : ‖zeroExtendLp K u‖=‖u‖ :=
  robin_indicator_norm K u
#print axioms zero_extend_ae
#print axioms zero_extend_norm
end RobinFull
