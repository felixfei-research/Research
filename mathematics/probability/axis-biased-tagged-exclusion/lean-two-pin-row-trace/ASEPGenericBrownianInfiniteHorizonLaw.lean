import ASEPGenericJ1CadlagLawExt
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
theorem asepGenericFiniteCharacteristicMeasureEquality {I:Type*}[Fintype I](μ ν:Measure (I→ℝ))
    [IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (h:∀k:I→ℝ,(∫x,asepCharacteristicPhase (∑i:I,k i*x i) ∂μ)=(∫x,asepCharacteristicPhase (∑i:I,k i*x i) ∂ν)):
    μ=ν:=by
  let P:ProbabilityMeasure (I→ℝ):=⟨μ,inferInstance⟩
  let Q:ProbabilityMeasure (I→ℝ):=⟨ν,inferInstance⟩
  have H:Tendsto (fun _:ℕ=>P) atTop (𝓝 Q):=by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    let g:C(I→ℝ,ℂ):=⟨fun x=>(f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
    have hg(x:I→ℝ):‖g x‖≤‖f‖:=by
      change ‖(f x:ℂ)‖≤‖f‖
      rw [Complex.norm_real]
      exact BoundedContinuousFunction.norm_coe_le_norm f x
    have HE:=asepGenericFiniteCharacteristicTestEquality μ ν h g ‖f‖ (norm_nonneg _) hg
    change (∫x,(f x:ℂ) ∂μ)=(∫x,(f x:ℂ) ∂ν) at HE
    rw [integral_complex_ofReal,integral_complex_ofReal] at HE
    change Tendsto (fun _:ℕ=>∫x,f x ∂μ) atTop (𝓝 (∫x,f x ∂ν))
    rw [show (∫x,f x ∂μ)=(∫x,f x ∂ν) by exact_mod_cast HE]
    exact tendsto_const_nhds
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique tendsto_const_nhds H)
def asepBrownianInfiniteHorizonVector (H:NNReal)(x:ASEPBrownianVectorPath):ASEPBrownianVectorPath:=
  (⟨fun t=>asepBrownianInfiniteEval x 0 (H*t.val.toNNReal),(asepBrownianInfiniteEvalTimeContinuous x 0).comp (continuous_const.mul (continuous_real_toNNReal.comp continuous_subtype_val))⟩,
   ⟨fun t=>asepBrownianInfiniteEval x 1 (H*t.val.toNNReal),(asepBrownianInfiniteEvalTimeContinuous x 1).comp (continuous_const.mul (continuous_real_toNNReal.comp continuous_subtype_val))⟩)
theorem asepBrownianInfiniteHorizonVectorEval (H:NNReal)(x:ASEPBrownianVectorPath)(k:Fin 2)(t:ASEPBrownianInterval):
    asepContinuousVectorEval (asepBrownianInfiniteHorizonVector H x) k t=asepBrownianInfiniteEval x k (H*t.val.toNNReal):=by
  fin_cases k <;> rfl
def asepBrownianInfiniteHorizonPath (H:NNReal)(x:ASEPBrownianVectorPath):ASEPJ1CadlagPath:=
  asepBrownianCadlagPath (asepBrownianInfiniteHorizonVector H x)
theorem asepBrownianInfiniteHorizonPathMeasurable (H:NNReal):Measurable (asepBrownianInfiniteHorizonPath H):=by
  apply asepJ1CadlagMeasurableOfCoordinates
  intro k t
  change Measurable (fun x=>asepContinuousVectorEval (asepBrownianInfiniteHorizonVector H x) k t)
  simp_rw [asepBrownianInfiniteHorizonVectorEval]
  exact (asepBrownianInfiniteEvalPathContinuous _ _).measurable
def asepBrownianInfiniteHorizonLaw (A B C:ℝ)(H:NNReal):ProbabilityMeasure ASEPJ1CadlagPath:=
  ⟨Measure.map (asepBrownianInfiniteHorizonPath H) (asepBrownianVectorBorelLaw A B C),
   Measure.isProbabilityMeasure_map (asepBrownianInfiniteHorizonPathMeasurable H).aemeasurable⟩
theorem asepBrownianInfiniteHorizonFiniteValueLaw {I:Type*}[Fintype I](A B C:ℝ)(H:NNReal)(t:I→ASEPBrownianInterval):
    Measure.map (fun x (i:I×Fin 2)=>asepBrownianInfiniteEval x i.2 (H*(t i.1).val.toNNReal)) (asepBrownianVectorBorelLaw A B C)=
      Measure.map (fun x (i:I×Fin 2)=>asepContinuousVectorEval x i.2 (t i.1))
        (asepBrownianVectorBorelLaw (Real.sqrt (H:ℝ)*A) (Real.sqrt (H:ℝ)*B) (Real.sqrt (H:ℝ)*C)):=by
  let f:=fun x (i:I×Fin 2)=>asepBrownianInfiniteEval x i.2 (H*(t i.1).val.toNNReal)
  let g:=fun x (i:I×Fin 2)=>asepContinuousVectorEval x i.2 (t i.1)
  have hf:Measurable f:=measurable_pi_lambda _ (fun i=>(asepBrownianInfiniteEvalPathContinuous _ _).measurable)
  have hg:Measurable g:=measurable_pi_lambda _ (fun i=>(asepContinuousVectorEvalPathContinuous _ _).measurable)
  let μ:=Measure.map f (asepBrownianVectorBorelLaw A B C)
  let ν:=Measure.map g (asepBrownianVectorBorelLaw (Real.sqrt (H:ℝ)*A) (Real.sqrt (H:ℝ)*B) (Real.sqrt (H:ℝ)*C))
  haveI:IsProbabilityMeasure μ:=Measure.isProbabilityMeasure_map hf.aemeasurable
  haveI:IsProbabilityMeasure ν:=Measure.isProbabilityMeasure_map hg.aemeasurable
  change μ=ν
  apply asepGenericFiniteCharacteristicMeasureEquality
  intro k
  let b:=fun y:(I×Fin 2→ℝ)=>asepCharacteristicPhase (∑i:I×Fin 2,k i*y i)
  have hb:Continuous b:=by unfold b asepCharacteristicPhase;fun_prop
  change (∫y,b y ∂μ)=(∫y,b y ∂ν)
  rw [integral_map hf.aemeasurable hb.measurable.aestronglyMeasurable,integral_map hg.aemeasurable hb.measurable.aestronglyMeasurable]
  unfold b f g
  rw [asepBrownianInfiniteValueCharacteristic A B C (fun i=>H*(t i).val.toNNReal) k,
    asepBrownianAllRealValueCharacteristic (Real.sqrt (H:ℝ)*A) (Real.sqrt (H:ℝ)*B) (Real.sqrt (H:ℝ)*C) t k]
  congr 6
  simp_rw [NNReal.coe_mul,Real.coe_toNNReal _ (t _).property.1]
  funext i
  apply Finset.sum_congr rfl
  intro j hj
  have hm:min ((H:ℝ)*(t i:ℝ)) ((H:ℝ)*(t j:ℝ))=(H:ℝ)*min (t i:ℝ) (t j:ℝ):=by
    by_cases h:(t i:ℝ)≤(t j:ℝ)
    · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h H.coe_nonneg)]
    · have hh:=le_of_not_ge h
      rw [min_eq_right hh,min_eq_right (mul_le_mul_of_nonneg_left hh H.coe_nonneg)]
  rw [hm]
  unfold asepBrownianCoeffDot
  have hs:Real.sqrt (H:ℝ)^2=(H:ℝ):=Real.sq_sqrt H.coe_nonneg
  calc
    _=Real.sqrt (H:ℝ)^2*min (t i:ℝ) (t j:ℝ)*((A*k (i,0)+B*k (i,1))*(A*k (j,0)+B*k (j,1))+(C*k (i,1))*(C*k (j,1))):=by rw [hs]
    _=_:=by ring
theorem asepBrownianInfiniteHorizonLawEquality (A B C:ℝ)(H:NNReal):
    asepBrownianInfiniteHorizonLaw A B C H=asepBrownianCadlagLaw (Real.sqrt (H:ℝ)*A) (Real.sqrt (H:ℝ)*B) (Real.sqrt (H:ℝ)*C):=by
  apply asepJ1CadlagLawExtByGrid
  intro n
  change Measure.map (asepJ1CadlagGrid n) (Measure.map (asepBrownianInfiniteHorizonPath H) (asepBrownianVectorBorelLaw A B C))=
    Measure.map (asepJ1CadlagGrid n) (Measure.map asepBrownianCadlagPath (asepBrownianVectorBorelLaw (Real.sqrt (H:ℝ)*A) (Real.sqrt (H:ℝ)*B) (Real.sqrt (H:ℝ)*C)))
  rw [Measure.map_map (asepJ1CadlagGridMeasurable n) (asepBrownianInfiniteHorizonPathMeasurable H),
    Measure.map_map (asepJ1CadlagGridMeasurable n) asepBrownianCadlagPathLipschitz.continuous.measurable]
  let t:=fun i:Fin (2^n+1)=>asepDyadicNode n i.val (Nat.le_of_lt_succ i.isLt)
  have he:(asepJ1CadlagGrid n)∘asepBrownianInfiniteHorizonPath H=
      fun x (i:Fin (2^n+1)×Fin 2)=>asepBrownianInfiniteEval x i.2 (H*(t i.1).val.toNNReal):=by
    funext x i
    exact asepBrownianInfiniteHorizonVectorEval H x i.2 _
  rw [he]
  exact asepBrownianInfiniteHorizonFiniteValueLaw A B C H t
#print axioms asepBrownianInfiniteHorizonLawEquality
#print axioms asepGenericFiniteCharacteristicMeasureEquality
#print axioms asepBrownianInfiniteHorizonVectorEval
#print axioms asepBrownianInfiniteHorizonPathMeasurable
#print axioms asepBrownianInfiniteHorizonFiniteValueLaw
end
end ASEPTwoPin
