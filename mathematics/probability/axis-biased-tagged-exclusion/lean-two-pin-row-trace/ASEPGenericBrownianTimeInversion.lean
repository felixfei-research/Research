import ASEPGenericBrownianPrefixReal
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
def asepBrownianTimeCompression (t:NNReal):ASEPBrownianInterval:=
  ⟨(t:ℝ)/(1+(t:ℝ)),⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩⟩
def asepBrownianInfiniteEval (x:ASEPBrownianVectorPath)(k:Fin 2)(t:NNReal):ℝ:=
  (1+(t:ℝ))*asepContinuousVectorEval x k (asepBrownianTimeCompression t)-
  (t:ℝ)*asepContinuousVectorEval x k ⊤
theorem asepBrownianTimeCompressionContinuous:Continuous asepBrownianTimeCompression:=by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.div (continuous_const.add continuous_subtype_val) (fun t=>by positivity)
theorem asepBrownianInfiniteEvalTimeContinuous (x:ASEPBrownianVectorPath)(k:Fin 2):
    Continuous (asepBrownianInfiniteEval x k):=by
  unfold asepBrownianInfiniteEval
  exact ((continuous_const.add continuous_subtype_val).mul ((asepContinuousVectorEvalTimeContinuous x k).comp asepBrownianTimeCompressionContinuous)).sub
    (continuous_subtype_val.mul continuous_const)
theorem asepBrownianInfiniteEvalPathContinuous (t:NNReal)(k:Fin 2):
    Continuous (fun x:ASEPBrownianVectorPath=>asepBrownianInfiniteEval x k t):=by
  unfold asepBrownianInfiniteEval
  exact (continuous_const.mul (asepContinuousVectorEvalPathContinuous _ _)).sub (continuous_const.mul (asepContinuousVectorEvalPathContinuous _ _))
theorem asepBrownianTimeCompressionCovariance (s t:NNReal):
    (1+(s:ℝ))*(1+(t:ℝ))*min (asepBrownianTimeCompression s:ℝ) (asepBrownianTimeCompression t:ℝ)-(s:ℝ)*(t:ℝ)=min (s:ℝ) (t:ℝ):=by
  have hs:0<1+(s:ℝ):=by positivity
  have ht:0<1+(t:ℝ):=by positivity
  change (1+(s:ℝ))*(1+(t:ℝ))*min ((s:ℝ)/(1+(s:ℝ))) ((t:ℝ)/(1+(t:ℝ)))-(s:ℝ)*(t:ℝ)=min (s:ℝ) (t:ℝ)
  by_cases h:(s:ℝ)≤(t:ℝ)
  · have h':(s:ℝ)/(1+(s:ℝ))≤(t:ℝ)/(1+(t:ℝ)):=(div_le_div_iff₀ hs ht).mpr (by nlinarith)
    rw [min_eq_left h,min_eq_left h']
    field_simp
    <;> ring
  · have h':(t:ℝ)≤(s:ℝ):=le_of_not_ge h
    have h'':(t:ℝ)/(1+(t:ℝ))≤(s:ℝ)/(1+(s:ℝ)):=(div_le_div_iff₀ ht hs).mpr (by nlinarith)
    rw [min_eq_right h',min_eq_right h'']
    field_simp
    <;> ring
#print axioms asepBrownianTimeCompressionContinuous
#print axioms asepBrownianInfiniteEvalTimeContinuous
#print axioms asepBrownianInfiniteEvalPathContinuous
#print axioms asepBrownianTimeCompressionCovariance
end
end ASEPTwoPin
