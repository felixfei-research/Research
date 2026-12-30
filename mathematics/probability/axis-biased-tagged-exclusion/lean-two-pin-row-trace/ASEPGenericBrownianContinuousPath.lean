import ASEPGenericDyadicPolygonMeasurable
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
abbrev ASEPBrownianInterval:=Set.Icc (0:ℝ) 1
abbrev ASEPBrownianPath:=C(ASEPBrownianInterval,ℝ)
local instance : MeasurableSpace ASEPBrownianPath := borel _
local instance : BorelSpace ASEPBrownianPath := ⟨rfl⟩
set_option maxHeartbeats 5000000
def asepBrownianGoodNoise:Set (ℕ→ℝ):={z|∀ᶠn:ℕ in atTop,∀k<2^n,|z (2^n+k)|≤asepDyadicThresholdBase^n}
theorem asepBrownianGoodNoiseMeasurable:MeasurableSet asepBrownianGoodNoise:=by
  have he:asepBrownianGoodNoise=⋃N:ℕ,⋂n:ℕ,⋂(_h:n≥N),⋂k:ℕ,⋂(_k:k<2^n),{z:ℕ→ℝ| |z (2^n+k)|≤asepDyadicThresholdBase^n}:=by
    ext z
    simp only [asepBrownianGoodNoise,Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_iInter]
    exact eventually_atTop
  rw [he]
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro h
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iInter
  intro hk
  exact measurableSet_le (continuous_abs.comp (continuous_apply _)).measurable measurable_const
theorem asepBrownianGoodNoiseAE:∀ᵐz∂asepInfiniteGaussian ℕ,z∈asepBrownianGoodNoise:=asepDyadicGaussianEventuallyNoiseBound ℕ id
def asepBrownianPathFromNoise (z:ℕ→ℝ):ASEPBrownianPath:=
  if h:z∈asepBrownianGoodNoise then (cauchySeq_tendsto_of_complete (asepDyadicPolygonMapCauchy z h)).choose else 0
theorem asepBrownianPathFromNoiseLimit (z:ℕ→ℝ)(hz:z∈asepBrownianGoodNoise):
    Tendsto (asepDyadicPolygonMap z) atTop (𝓝 (asepBrownianPathFromNoise z)):=by
  unfold asepBrownianPathFromNoise
  rw [dif_pos hz]
  exact (cauchySeq_tendsto_of_complete (asepDyadicPolygonMapCauchy z hz)).choose_spec
theorem asepBrownianPathFromNoiseMeasurable:Measurable asepBrownianPathFromNoise:=by
  let f:=fun n z=>if z∈asepBrownianGoodNoise then asepDyadicPolygonMap z n else 0
  have hf(n:ℕ):Measurable (f n):=Measurable.piecewise asepBrownianGoodNoiseMeasurable (asepDyadicPolygonMapContinuous n).measurable measurable_const
  apply measurable_of_tendsto_metrizable hf
  rw [tendsto_pi_nhds]
  intro z
  by_cases hz:z∈asepBrownianGoodNoise
  · simpa only [f,if_pos hz] using asepBrownianPathFromNoiseLimit z hz
  · simp only [f,if_neg hz,asepBrownianPathFromNoise,dif_neg hz]
    exact tendsto_const_nhds
def asepBrownianStandardLaw:Measure ASEPBrownianPath:=Measure.map asepBrownianPathFromNoise (asepInfiniteGaussian ℕ)
instance :IsProbabilityMeasure asepBrownianStandardLaw:=Measure.isProbabilityMeasure_map asepBrownianPathFromNoiseMeasurable.aemeasurable
#print axioms asepBrownianGoodNoiseMeasurable
#print axioms asepBrownianGoodNoiseAE
#print axioms asepBrownianPathFromNoiseLimit
#print axioms asepBrownianPathFromNoiseMeasurable
end
end ASEPTwoPin
