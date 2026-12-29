import ASEPFiniteRangeMarkedUniformPathCompletion
import ASEPActualPalmMarkedAdaptivePointwiseLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeMarkedCompletedEnvMartingale (D:Finset Site) (ρ:ℝ) (p:Site→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ) (t:NNReal):(ASEPFiniteRangeMarkedRealTimePath D)→ℝ:=
  actualPalmPointwiseRealLimit (fun n=>asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) t)

theorem asepFiniteRangeMarkedCompletedEnvMartingaleAdapted (D:Finset Site) (ρ:ℝ) (p:Site→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ) (t:NNReal):
    @StronglyMeasurable (ASEPFiniteRangeMarkedRealTimePath D) ℝ _ ((asepFiniteRangeMarkedNaturalPast D) t) (asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r t):=by
  letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D):=(asepFiniteRangeMarkedNaturalPast D) t
  exact (actualPalmPointwiseRealLimitMeasurable _ (fun n=>(asepFiniteRangeMarkedEnvMartingaleAdapted D ρ p (V (r n)) (g (r n)) t).measurable)).stronglyMeasurable

#print axioms asepFiniteRangeMarkedCompletedEnvMartingaleAdapted
end
end ASEPTwoPin
