import ASEPGenericBrownianAllRealDisjointBlocks
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
def asepBrownianDisjointBlockIncrement {I:Type*}(s t:I→ASEPBrownianInterval)(x:ASEPBrownianVectorPath)(i:I×Fin 2):ℝ:=
  asepContinuousVectorEval x i.2 (t i.1)-asepContinuousVectorEval x i.2 (s i.1)
theorem asepBrownianDisjointBlockIncrementContinuous {I:Type*}(s t:I→ASEPBrownianInterval):
    Continuous (asepBrownianDisjointBlockIncrement s t):=by
  apply continuous_pi
  intro i
  exact (asepContinuousVectorEvalPathContinuous _ _).sub (asepContinuousVectorEvalPathContinuous _ _)
def asepBrownianBlockWidth {I:Type*}(s t:I→ASEPBrownianInterval)(i:I):NNReal:=((t i:ℝ)-(s i:ℝ)).toNNReal
theorem asepBrownianAllRealDisjointBlockWeak {I:Type*}[Fintype I](A B C:ℝ)(s t:I→ASEPBrownianInterval)
    (hst:∀i,s i≤t i)(hdisj:∀i j,i≠j→t i≤s j∨t j≤s i)
    (f:C(I×Fin 2→ℝ,ℂ))(M:ℝ)(hM:0≤M)(hf:∀x,‖f x‖≤M):
    (∫x,f (asepBrownianDisjointBlockIncrement s t x) ∂asepBrownianVectorBorelLaw A B C)=
      ∫x,f x ∂asepFiniteLinearGaussian (asepTwoAxisGaussianBlockMatrix A B C (asepBrownianBlockWidth s t)):=by
  let μ:=Measure.map (asepBrownianDisjointBlockIncrement s t) (asepBrownianVectorBorelLaw A B C)
  haveI:IsProbabilityMeasure μ:=Measure.isProbabilityMeasure_map (asepBrownianDisjointBlockIncrementContinuous s t).measurable.aemeasurable
  let ν:=asepFiniteLinearGaussian (asepTwoAxisGaussianBlockMatrix A B C (asepBrownianBlockWidth s t))
  have H(g:C(I×Fin 2→ℝ,ℂ)):(∫x,g x ∂μ)=(∫x,g (asepBrownianDisjointBlockIncrement s t x) ∂asepBrownianVectorBorelLaw A B C):=
    integral_map (asepBrownianDisjointBlockIncrementContinuous s t).measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable
  have hchar(k:I×Fin 2→ℝ):(∫x,asepCharacteristicPhase (∑i:I×Fin 2,k i*x i) ∂μ)=(∫x,asepCharacteristicPhase (∑i:I×Fin 2,k i*x i) ∂ν):=by
    let g:C(I×Fin 2→ℝ,ℂ):=⟨fun x=>asepCharacteristicPhase (∑i:I×Fin 2,k i*x i),by unfold asepCharacteristicPhase;fun_prop⟩
    change (∫x,g x ∂μ)=_
    rw [H]
    change (∫x,asepCharacteristicPhase (∑i:I×Fin 2,k i*(asepContinuousVectorEval x i.2 (t i.1)-asepContinuousVectorEval x i.2 (s i.1))) ∂asepBrownianVectorBorelLaw A B C)=_
    rw [asepBrownianAllRealDisjointBlockCharacteristic A B C s t hst hdisj]
    unfold ν
    rw [asepFiniteLinearGaussianCharacteristic,asepTwoAxisGaussianBlockMatrixForm]
    have h(i:I):((asepBrownianBlockWidth s t i:NNReal):ℝ)=(t i:ℝ)-(s i:ℝ):=Real.coe_toNNReal _ (sub_nonneg.mpr (hst i))
    simp_rw [h]
  rw [←H f]
  exact asepGenericFiniteCharacteristicTestEquality μ ν hchar f M hM hf
theorem asepBrownianVectorStartsZero (A B C:ℝ):
    ∀ᵐx∂asepBrownianVectorBorelLaw A B C,∀k:Fin 2,asepContinuousVectorEval x k (asepDyadicNode 0 0 (by decide))=0:=by
  apply (ae_map_iff (asepBrownianVectorFromNoiseBorel A B C).aemeasurable _).2
  · filter_upwards [asepBrownianBothGoodNoiseAE] with z hz
    have hg:z∈asepBrownianBothGoodNoise:=hz
    have h0:=asepBrownianNodeValue (fun j=>z (j,0)) (hz 0) 0 0 (by decide)
    have h1:=asepBrownianNodeValue (fun j=>z (j,1)) (hz 1) 0 0 (by decide)
    rw [asepDyadicPolygonNodeValue] at h0 h1
    simp at h0 h1
    intro k
    fin_cases k <;> simp [asepContinuousVectorEval,asepBrownianVectorFromNoise,hg,asepBrownianNoiseAxis,h0,h1]
  · rw [show {x:ASEPBrownianVectorPath|∀k:Fin 2,asepContinuousVectorEval x k (asepDyadicNode 0 0 (by decide))=0}=
      ⋂k:Fin 2,{x:ASEPBrownianVectorPath|asepContinuousVectorEval x k (asepDyadicNode 0 0 (by decide))=0} by ext x;simp]
    exact MeasurableSet.iInter fun k=>measurableSet_eq_fun (asepContinuousVectorEvalPathContinuous _ k).measurable measurable_const
#print axioms asepBrownianDisjointBlockIncrementContinuous
#print axioms asepBrownianAllRealDisjointBlockWeak
#print axioms asepBrownianVectorStartsZero
end
end ASEPTwoPin
