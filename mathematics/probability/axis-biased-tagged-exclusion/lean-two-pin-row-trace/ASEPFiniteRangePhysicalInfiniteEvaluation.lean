import ASEPGenericJ1InfiniteReconstruction
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepFiniteRangePhysicalInfiniteEval (D:Finset Site)(ρ:ℝ)(p:Site→ℝ)(r:ℝ)(z:ASEPFiniteRangeMarkedRealTimePath D)(k:Fin 2)(T:NNReal):
    asepJ1InfiniteEval (asepFiniteRangePhysicalInfinitePath D ρ p r z) k T=
      r⁻¹*asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k ((r^2).toNNReal*T) z:=by
  let n:=⌈(T:ℝ)⌉₊
  rw [asepJ1InfiniteEvalAtHorizon _ k T n (asepJ1CeilHorizonBound T)]
  change (asepFiniteRangePhysicalHorizonCadlagPath D ρ p (asepJ1IntegerHorizon n) r z).val.eval k _=_
  rw [asepFiniteRangePhysicalHorizonCadlagEval D ρ p _ (asepJ1IntegerHorizonPos n),mul_assoc,asepJ1NormalizeHorizonTimeEval]
theorem asepBrownianInfinitePathEval (z:ASEPBrownianVectorPath)(k:Fin 2)(T:NNReal):
    asepJ1InfiniteEval (asepBrownianInfinitePath z) k T=asepBrownianInfiniteEval z k T:=by
  let n:=⌈(T:ℝ)⌉₊
  rw [asepJ1InfiniteEvalAtHorizon _ k T n (asepJ1CeilHorizonBound T)]
  change asepContinuousVectorEval (asepBrownianInfiniteHorizonVector (asepJ1IntegerHorizon n) z) k (asepJ1NormalizeHorizonTime T n (asepJ1CeilHorizonBound T))=_
  rw [asepBrownianInfiniteHorizonVectorEval,asepJ1NormalizeHorizonTimeEval]
theorem asepBrownianInfinitePathContinuous (z:ASEPBrownianVectorPath)(k:Fin 2):
    Continuous (asepJ1InfiniteEval (asepBrownianInfinitePath z) k):=by
  change Continuous (fun t=>asepJ1InfiniteEval (asepBrownianInfinitePath z) k t)
  simp_rw [asepBrownianInfinitePathEval]
  exact asepBrownianInfiniteEvalTimeContinuous z k
def asepJ1InfiniteHorizonRestrict (H:NNReal)(x:ASEPJ1InfiniteCadlagPath):
    ASEPJ1CadlagPath:=asepJ1CadlagPrefix
      (asepJ1NormalizeHorizonTime H ⌈(H:ℝ)⌉₊ (asepJ1CeilHorizonBound H)) (x.val.path ⌈(H:ℝ)⌉₊)
theorem asepJ1InfiniteHorizonRestrictEval (H:NNReal)(x:ASEPJ1InfiniteCadlagPath)(k:Fin 2)(t:ASEPBrownianInterval):
    (asepJ1InfiniteHorizonRestrict H x).val.eval k t=asepJ1InfiniteEval x k (H*t.val.toNNReal):=by
  let n:=⌈(H:ℝ)⌉₊
  have ht:t.val.toNNReal≤1:=by
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ t.property.1]
    exact t.property.2
  have hh:H*t.val.toNNReal≤H:=by simpa using (mul_le_mul_left' ht H)
  have h:H*t.val.toNNReal≤asepJ1IntegerHorizon n:=hh.trans (asepJ1CeilHorizonBound H)
  rw [asepJ1InfiniteEvalAtHorizon x k _ n h]
  change (x.val.path n).val.eval k (asepJ1PrefixTime (asepJ1NormalizeHorizonTime H n (asepJ1CeilHorizonBound H)) t)=_
  congr 1
  symm
  apply asepJ1NormalizeHorizonTimeUnique
  apply NNReal.eq
  push_cast
  rw [Real.coe_toNNReal _ (asepJ1PrefixTime _ _).property.1,Real.coe_toNNReal _ t.property.1]
  change (asepJ1IntegerHorizon n:ℝ)*((H:ℝ)/(asepJ1IntegerHorizon n:ℝ)*(t:ℝ))=(H:ℝ)*(t:ℝ)
  have hh:(asepJ1IntegerHorizon n:ℝ)≠0:=by exact_mod_cast (asepJ1IntegerHorizonPos n).ne'
  field_simp
theorem asepJ1InfiniteHorizonRestrictMeasurable (H:NNReal):Measurable (asepJ1InfiniteHorizonRestrict H):=
  (asepJ1CadlagPrefixMeasurable _).comp ((asepJ1HorizonCoordinateLipschitz _).continuous.measurable.comp measurable_subtype_coe)
theorem asepJ1InfiniteHorizonRestrictContinuousAt (H:NNReal)(x:ASEPJ1InfiniteCadlagPath)
    (h:∀k,Continuous (asepJ1InfiniteEval x k)):ContinuousAt (asepJ1InfiniteHorizonRestrict H) x:=by
  let n:=⌈(H:ℝ)⌉₊
  have hh:∀k,Continuous ((x.val.path n).val.eval k):=by
    intro k
    have he:(fun t:ASEPBrownianInterval=>(x.val.path n).val.eval k t)=fun t=>asepJ1InfiniteEval x k (asepJ1IntegerHorizon n*t.val.toNNReal):=by
      funext t;exact (asepJ1InfiniteEvalHorizon x k n t).symm
    change Continuous (fun t=>(x.val.path n).val.eval k t)
    rw [he]
    exact (h k).comp (continuous_const.mul (continuous_real_toNNReal.comp continuous_subtype_val))
  change ContinuousAt ((asepJ1CadlagPrefix (asepJ1NormalizeHorizonTime H n (asepJ1CeilHorizonBound H))) ∘ (fun y:ASEPJ1InfiniteCadlagPath=>y.val.path n)) x
  have hc:ContinuousAt (fun y:ASEPJ1InfiniteCadlagPath=>y.val.path n) x:=((asepJ1HorizonCoordinateLipschitz n).continuous.comp continuous_subtype_val).continuousAt
  exact (asepJ1CadlagPrefixContinuousAt (asepJ1NormalizeHorizonTime H n (asepJ1CeilHorizonBound H)) (x.val.path n) hh).comp (f:=fun y:ASEPJ1InfiniteCadlagPath=>y.val.path n) hc
theorem asepJ1InfiniteLocalJ1AtContinuousLimit {ι:Type*}(l:Filter ι)(x:ι→ASEPJ1InfiniteCadlagPath)(y:ASEPJ1InfiniteCadlagPath)
    (h:Tendsto x l (𝓝 y))(hy:∀k,Continuous (asepJ1InfiniteEval y k)):
    ∀H:NNReal,Tendsto (fun a=>asepJ1InfiniteHorizonRestrict H (x a)) l (𝓝 (asepJ1InfiniteHorizonRestrict H y)):=by
  intro H
  exact (asepJ1InfiniteHorizonRestrictContinuousAt H y hy).tendsto.comp h
#print axioms asepFiniteRangePhysicalInfiniteEval
#print axioms asepBrownianInfinitePathEval
#print axioms asepBrownianInfinitePathContinuous
#print axioms asepJ1InfiniteHorizonRestrictEval
#print axioms asepJ1InfiniteHorizonRestrictMeasurable
#print axioms asepJ1InfiniteHorizonRestrictContinuousAt
#print axioms asepJ1InfiniteLocalJ1AtContinuousLimit
end
end ASEPTwoPin
