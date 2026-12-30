import ASEPGenericBrownianVectorDyadicChar
import ASEPGenericFiniteWeakCharacteristic
import ASEPGenericFiniteTail
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianPath := borel _
local instance : BorelSpace ASEPBrownianPath := ⟨rfl⟩
set_option maxHeartbeats 5000000
theorem asepGenericFiniteCharacteristicTestEquality {I:Type*}[Fintype I](μ ν:Measure (I→ℝ))
    [IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (h:∀k:I→ℝ,(∫x,asepCharacteristicPhase (∑i:I,k i*x i) ∂μ)=(∫x,asepCharacteristicPhase (∑i:I,k i*x i) ∂ν))
    (f:C(I→ℝ,ℂ))(B:ℝ)(hB:0≤B)(hf:∀x,‖f x‖≤B):
    (∫x,f x ∂μ)=(∫x,f x ∂ν):=by
  have hchar(k:I→ℝ):Tendsto (fun _:ℕ=>∫x,asepCharacteristicPhase (∑i:I,k i*x i) ∂μ) atTop
      (𝓝 (∫x,asepCharacteristicPhase (∑i:I,k i*x i) ∂ν)):=by rw [←h k];exact tendsto_const_nhds
  have ht:∀δ:ℝ,0<δ→∃R:ℝ,0<R∧(∀ᶠn:ℕ in atTop,μ.real {x|∃i:I,R< |x i|}<δ)∧ν.real {x|∃i:I,R< |x i|}<δ:=by
    intro δ hδ
    have hμ:∀ᶠn:ℕ in atTop,μ.real {x|∃i:I,(n:ℝ)< |x i|}<δ:=(asepGenericFiniteTailDecay μ).eventually (gt_mem_nhds hδ)
    have hν:∀ᶠn:ℕ in atTop,ν.real {x|∃i:I,(n:ℝ)< |x i|}<δ:=(asepGenericFiniteTailDecay ν).eventually (gt_mem_nhds hδ)
    obtain ⟨N,hN⟩:∃n:ℕ,0<n∧μ.real {x|∃i:I,(n:ℝ)< |x i|}<δ∧ν.real {x|∃i:I,(n:ℝ)< |x i|}<δ:=
      (show ∀ᶠn:ℕ in atTop,0<n∧μ.real {x|∃i:I,(n:ℝ)< |x i|}<δ∧ν.real {x|∃i:I,(n:ℝ)< |x i|}<δ from (eventually_gt_atTop 0).and (hμ.and hν)).exists
    exact ⟨N,by exact_mod_cast hN.1,Eventually.of_forall fun _=>hN.2.1,hN.2.2⟩
  have H:=asepGenericFiniteWeakCharacteristic (atTop:Filter ℕ) (fun _=>μ) ν hchar ht f B hB hf
  exact tendsto_nhds_unique tendsto_const_nhds H
theorem asepBrownianVectorDyadicIncrementMeasurable (n:ℕ):Measurable (fun x:ASEPBrownianVectorPath=>asepBrownianVectorDyadicIncrement n x):=by
  apply measurable_pi_lambda
  intro i
  unfold asepBrownianVectorDyadicIncrement
  by_cases h:i.2=0
  · simp only [h,if_true]
    exact ((continuous_eval_const _).measurable.comp measurable_fst).sub ((continuous_eval_const _).measurable.comp measurable_fst)
  · simp only [h,if_false]
    exact ((continuous_eval_const _).measurable.comp measurable_snd).sub ((continuous_eval_const _).measurable.comp measurable_snd)
def asepDyadicWidth (n:ℕ):NNReal:=((2:NNReal)^n)⁻¹
theorem asepBrownianVectorDyadicWeak (A B C:ℝ)(n:ℕ)(f:C(Fin (2^n)×Fin 2→ℝ,ℂ))(M:ℝ)(hM:0≤M)(hf:∀x,‖f x‖≤M):
    (∫x,f (asepBrownianVectorDyadicIncrement n x) ∂asepBrownianVectorLaw A B C)=
      ∫x,f x ∂asepFiniteLinearGaussian (asepTwoAxisGaussianBlockMatrix A B C (fun _:Fin (2^n)=>asepDyadicWidth n)):=by
  let μ:=Measure.map (asepBrownianVectorDyadicIncrement n) (asepBrownianVectorLaw A B C)
  haveI:IsProbabilityMeasure μ:=Measure.isProbabilityMeasure_map (asepBrownianVectorDyadicIncrementMeasurable n).aemeasurable
  let ν:=asepFiniteLinearGaussian (asepTwoAxisGaussianBlockMatrix A B C (fun _:Fin (2^n)=>asepDyadicWidth n))
  have H(g:C(Fin (2^n)×Fin 2→ℝ,ℂ)):(∫x,g x ∂μ)=(∫x,g (asepBrownianVectorDyadicIncrement n x) ∂asepBrownianVectorLaw A B C):=
    integral_map (asepBrownianVectorDyadicIncrementMeasurable n).aemeasurable g.continuous.measurable.aestronglyMeasurable
  have hchar(k:Fin (2^n)×Fin 2→ℝ):(∫x,asepCharacteristicPhase (∑i:Fin (2^n)×Fin 2,k i*x i) ∂μ)=(∫x,asepCharacteristicPhase (∑i:Fin (2^n)×Fin 2,k i*x i) ∂ν):=by
    let g:C(Fin (2^n)×Fin 2→ℝ,ℂ):=⟨fun x=>asepCharacteristicPhase (∑i:Fin (2^n)×Fin 2,k i*x i),by unfold asepCharacteristicPhase;fun_prop⟩
    change (∫x,g x ∂μ)=_
    rw [H]
    change (∫x,asepCharacteristicPhase (∑i:Fin (2^n)×Fin 2,k i*asepBrownianVectorDyadicIncrement n x i) ∂asepBrownianVectorLaw A B C)=_
    rw [asepBrownianVectorDyadicCharacteristic]
    unfold ν
    rw [asepFiniteLinearGaussianCharacteristic,asepTwoAxisGaussianBlockMatrixForm]
    simp [asepDyadicWidth]
  rw [←H f]
  exact asepGenericFiniteCharacteristicTestEquality μ ν hchar f M hM hf
#print axioms asepGenericFiniteCharacteristicTestEquality
#print axioms asepBrownianVectorDyadicIncrementMeasurable
#print axioms asepBrownianVectorDyadicWeak
end
end ASEPTwoPin
