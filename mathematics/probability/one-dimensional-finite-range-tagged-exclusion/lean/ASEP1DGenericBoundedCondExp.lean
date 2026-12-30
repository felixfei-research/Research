import ASEP1DAmbientWeightedGlobalZero
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def clippedConditional {Ω:Type*} [m0:MeasurableSpace Ω] (m:MeasurableSpace Ω) (μ:@Measure Ω m0) (B:Set Ω):Ω→ℝ:=
  fun ω=>max 0 (min 1 ((@condExp Ω ℝ m m0 _ _ _ μ (B.indicator (fun _=>(1:ℝ)))) ω))
theorem clippedConditional_measurable {Ω:Type*} [m0:MeasurableSpace Ω] (m:MeasurableSpace Ω) (μ:@Measure Ω m0) (B:Set Ω):
    @Measurable Ω ℝ m _ (@clippedConditional Ω m0 m μ B):=by
  unfold clippedConditional
  exact measurable_const.max (measurable_const.min (stronglyMeasurable_condExp (m:=m) (m₀:=m0) (μ:=μ)).measurable)
theorem clippedConditional_bounds {Ω:Type*} [m0:MeasurableSpace Ω] (m:MeasurableSpace Ω) (μ:@Measure Ω m0) (B:Set Ω) (ω:Ω):
    0≤@clippedConditional Ω m0 m μ B ω∧@clippedConditional Ω m0 m μ B ω≤1:=by
  unfold clippedConditional
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)
theorem clippedConditional_exactAE {Ω:Type*} [m0:MeasurableSpace Ω] (m:MeasurableSpace Ω) (hm:m≤m0)
    (μ:@Measure Ω m0) [IsFiniteMeasure μ] (B:Set Ω) (hB:@MeasurableSet Ω m0 B):
    @clippedConditional Ω m0 m μ B=ᵐ[μ] @condExp Ω ℝ m m0 _ _ _ μ (B.indicator (fun _=>(1:ℝ))):=by
  letI : MeasurableSpace Ω := m0
  let f:=B.indicator (fun _=>(1:ℝ))
  have hf:Integrable f μ:=(integrable_const (1:ℝ)).indicator hB
  have h0:∀ᵐω∂μ,(0:ℝ)≤f ω:=Eventually.of_forall fun ω=>by unfold f;by_cases h:ω∈B<;>simp [h]
  have h1:∀ᵐω∂μ,f ω≤(1:ℝ):=Eventually.of_forall fun ω=>by unfold f;by_cases h:ω∈B<;>simp [h]
  have H0:=condExp_mono (m:=m) (integrable_const (0:ℝ)) hf h0
  have H1:=condExp_mono (m:=m) hf (integrable_const (1:ℝ)) h1
  rw [condExp_const hm 0] at H0
  rw [condExp_const hm 1] at H1
  filter_upwards [H0,H1] with ω hω0 hω1
  change 0≤@condExp Ω ℝ m m0 _ _ _ μ f ω at hω0
  change @condExp Ω ℝ m m0 _ _ _ μ f ω≤1 at hω1
  change max 0 (min 1 (@condExp Ω ℝ m m0 _ _ _ μ f ω))=@condExp Ω ℝ m m0 _ _ _ μ f ω
  rw [min_eq_right hω1,max_eq_right hω0]
#print axioms clippedConditional_measurable
#print axioms clippedConditional_bounds
#print axioms clippedConditional_exactAE
end
end ASEP1D
