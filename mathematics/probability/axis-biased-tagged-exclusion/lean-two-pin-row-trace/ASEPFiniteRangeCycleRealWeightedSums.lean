import ASEPFiniteRangeCycleOutsidePhysicalMean
import ASEPFiniteRangeCycleOutsideArrowIncrement
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeCycleInsidePalmRealWeightedSum {ι:Type*} [Fintype ι]
    (ρ:ℝ) (F:ASEPFiniteRangeCycleState ι→ℝ):
    (∑a,asepFiniteRangeCyclePalmWeight ρ 1 a*F a)=
      ∑t:ι,∑m:({j:ι//j≠t})→Bool,actualBernoulliProductWeight ρ m*F (asepFiniteRangeCycleInsideMask t m):=by
  have H:=asepFiniteRangeCycleInsidePalmWeightedSum ρ (fun a=>(F a:ℂ))
  have H0:=congrArg Complex.re H
  simpa only [Complex.re_sum,←Complex.ofReal_mul,Complex.ofReal_re] using H0

theorem asepFiniteRangeCycleOutsidePalmRealWeightedSum {ι:Type*} [Fintype ι]
    (ρ:ℝ) (F:ASEPFiniteRangeCycleState ι→ℝ):
    (∑a,asepFiniteRangeCyclePalmWeight ρ 0 a*F a)=
      ∑m:ι→Bool,actualBernoulliProductWeight ρ m*F (asepFiniteRangeCycleOutsideMask m):=by
  have H:=asepFiniteRangeCycleOutsidePalmWeightedSum ρ (fun a=>(F a:ℂ))
  have H0:=congrArg Complex.re H
  simpa only [Complex.re_sum,←Complex.ofReal_mul,Complex.ofReal_re] using H0

#print axioms asepFiniteRangeCycleInsidePalmRealWeightedSum
#print axioms asepFiniteRangeCycleOutsidePalmRealWeightedSum
end
end ASEPTwoPin
