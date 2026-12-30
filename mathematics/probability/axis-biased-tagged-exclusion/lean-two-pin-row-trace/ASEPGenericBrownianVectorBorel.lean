import ASEPGenericDyadicReconstruction
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
section
local instance : MeasurableSpace ASEPBrownianPath := borel _
local instance : BorelSpace ASEPBrownianPath := ⟨rfl⟩
theorem asepBrownianNoiseDyadicWeak (A B C:ℝ)(n:ℕ)(f:C(Fin (2^n)×Fin 2→ℝ,ℂ))(M:ℝ)(hM:0≤M)(hf:∀x,‖f x‖≤M):
    (∫z,f (asepBrownianVectorDyadicIncrement n (asepBrownianVectorFromNoise A B C z)) ∂asepInfiniteGaussian (ℕ×Fin 2))=
      ∫x,f x ∂asepFiniteLinearGaussian (asepTwoAxisGaussianBlockMatrix A B C (fun _:Fin (2^n)=>asepDyadicWidth n)):=by
  have h':(∫x,f (asepBrownianVectorDyadicIncrement n x) ∂asepBrownianVectorLaw A B C)=
    ∫z,f (asepBrownianVectorDyadicIncrement n (asepBrownianVectorFromNoise A B C z)) ∂asepInfiniteGaussian (ℕ×Fin 2):=
    integral_map (asepBrownianVectorFromNoiseMeasurable A B C).aemeasurable (f.continuous.measurable.comp (asepBrownianVectorDyadicIncrementMeasurable n)).aestronglyMeasurable
  rw [←h']
  exact asepBrownianVectorDyadicWeak A B C n f M hM hf
end
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 5000000
def asepBrownianVectorPolygon (A B C:ℝ)(n:ℕ)(z:ℕ×Fin 2→ℝ):ASEPBrownianVectorPath:=
  (A•asepDyadicPolygonMap (fun j=>z (j,0)) n,B•asepDyadicPolygonMap (fun j=>z (j,0)) n+C•asepDyadicPolygonMap (fun j=>z (j,1)) n)
theorem asepBrownianVectorPolygonContinuous (A B C:ℝ)(n:ℕ):Continuous (asepBrownianVectorPolygon A B C n):=by
  have hc(l:Fin 2):Continuous (fun z:ℕ×Fin 2→ℝ=>asepDyadicPolygonMap (fun j=>z (j,l)) n):=(asepDyadicPolygonMapContinuous n).comp (continuous_pi fun j=>continuous_apply (j,l))
  exact ((hc 0).const_smul A).prodMk (((hc 0).const_smul B).add ((hc 1).const_smul C))
theorem asepBrownianVectorFromNoiseBorel (A B C:ℝ):Measurable (asepBrownianVectorFromNoise A B C):=by
  let f:=fun n (z:ℕ×Fin 2→ℝ)=>if z∈asepBrownianBothGoodNoise then asepBrownianVectorPolygon A B C n z else 0
  have hm(n:ℕ):Measurable (f n):=Measurable.piecewise asepBrownianBothGoodNoiseMeasurable (asepBrownianVectorPolygonContinuous A B C n).measurable measurable_const
  apply measurable_of_tendsto_metrizable hm
  rw [tendsto_pi_nhds]
  intro z
  by_cases hz:z∈asepBrownianBothGoodNoise
  · simp only [f,if_pos hz,asepBrownianVectorPolygon,asepBrownianVectorFromNoise,asepBrownianNoiseAxis]
    exact ((asepBrownianPathFromNoiseLimit _ (hz 0)).const_smul A).prodMk_nhds
      (((asepBrownianPathFromNoiseLimit _ (hz 0)).const_smul B).add ((asepBrownianPathFromNoiseLimit _ (hz 1)).const_smul C))
  · simp only [f,if_neg hz,asepBrownianVectorFromNoise]
    exact tendsto_const_nhds
def asepBrownianVectorBorelLaw (A B C:ℝ):Measure ASEPBrownianVectorPath:=
  Measure.map (asepBrownianVectorFromNoise A B C) (asepInfiniteGaussian (ℕ×Fin 2))
instance (A B C:ℝ):IsProbabilityMeasure (asepBrownianVectorBorelLaw A B C):=
  Measure.isProbabilityMeasure_map (asepBrownianVectorFromNoiseBorel A B C).aemeasurable
theorem asepBrownianVectorBorelDyadicWeak (A B C:ℝ)(n:ℕ)(f:C(Fin (2^n)×Fin 2→ℝ,ℂ))(M:ℝ)(hM:0≤M)(hf:∀x,‖f x‖≤M):
    (∫x,f (asepBrownianVectorDyadicIncrement n x) ∂asepBrownianVectorBorelLaw A B C)=
      ∫x,f x ∂asepFiniteLinearGaussian (asepTwoAxisGaussianBlockMatrix A B C (fun _:Fin (2^n)=>asepDyadicWidth n)):=by
  have h:(∫x,f (asepBrownianVectorDyadicIncrement n x) ∂asepBrownianVectorBorelLaw A B C)=
    ∫z,f (asepBrownianVectorDyadicIncrement n (asepBrownianVectorFromNoise A B C z)) ∂asepInfiniteGaussian (ℕ×Fin 2):=
    integral_map (asepBrownianVectorFromNoiseBorel A B C).aemeasurable (f.continuous.comp (asepBrownianVectorDyadicIncrementContinuous n)).measurable.aestronglyMeasurable

  rw [h]
  exact asepBrownianNoiseDyadicWeak A B C n f M hM hf
#print axioms asepBrownianNoiseDyadicWeak
#print axioms asepBrownianVectorPolygonContinuous
#print axioms asepBrownianVectorFromNoiseBorel
#print axioms asepBrownianVectorBorelDyadicWeak
end
end ASEPTwoPin
