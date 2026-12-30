import ASEPGenericBrownianInfiniteDisjointLaw
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
def asepJ1GlobalCadlag (f:Fin 2→NNReal→ℝ):Prop:=
    ∀k,(∀t:NNReal,ContinuousWithinAt (f k) (Set.Ici t) t)∧
      (∀t:NNReal,∃a:ℝ,Tendsto (f k) (𝓝[Set.Iio t] t) (𝓝 a))
def asepJ1GlobalRestriction (f:Fin 2→NNReal→ℝ)(H:NNReal):ASEPJ1Path:=
  ⟨fun k t=>f k (H*t.val.toNNReal)⟩
theorem asepJ1GlobalRestrictionCadlag (f:Fin 2→NNReal→ℝ)(hf:asepJ1GlobalCadlag f)(H:NNReal)(hH:0<H):
    asepJ1Cadlag (asepJ1GlobalRestriction f H):=by
  let c:=fun t:ASEPBrownianInterval=>H*t.val.toNNReal
  have hc:Continuous c:=continuous_const.mul (continuous_real_toNNReal.comp continuous_subtype_val)
  have hm:StrictMono c:=by
    intro u v huv
    apply mul_lt_mul_of_pos_left _ hH
    apply NNReal.coe_lt_coe.mp
    rw [Real.coe_toNNReal _ u.property.1,Real.coe_toNNReal _ v.property.1]
    exact huv
  constructor
  · intro k t
    have Hc:Tendsto c (𝓝[Set.Ici t] t) (𝓝[Set.Ici (c t)] (c t)):=by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,(show ∀ᶠu in 𝓝[Set.Ici t] t,u∈Set.Ici t from self_mem_nhdsWithin).mono (fun u hu=>hm.monotone hu)⟩
    have h:(Tendsto (f k) (𝓝[Set.Ici (c t)] (c t)) (𝓝 (f k (c t)))):=(hf k).1 _
    exact h.comp Hc
  · intro k t
    obtain ⟨a,ha⟩:∃a:ℝ,Tendsto (f k) (𝓝[Set.Iio (c t)] (c t)) (𝓝 a):=(hf k).2 _
    refine ⟨a,?_⟩
    have Hc:Tendsto c (𝓝[Set.Iio t] t) (𝓝[Set.Iio (c t)] (c t)):=by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,(show ∀ᶠu in 𝓝[Set.Iio t] t,u∈Set.Iio t from self_mem_nhdsWithin).mono (fun u hu=>hm hu)⟩
    exact ha.comp Hc
def asepJ1GlobalFunctionFamily (f:Fin 2→NNReal→ℝ)(hf:asepJ1GlobalCadlag f):ASEPJ1HorizonFamily:=
  ⟨fun n=>⟨asepJ1GlobalRestriction f (asepJ1IntegerHorizon n),asepJ1GlobalRestrictionCadlag f hf _ (asepJ1IntegerHorizonPos n)⟩⟩
theorem asepJ1GlobalFunctionFamilyConsistent (f:Fin 2→NNReal→ℝ)(hf:asepJ1GlobalCadlag f):
    asepJ1ConsistentHorizon (asepJ1GlobalFunctionFamily f hf):=by
  intro n m h
  apply Subtype.ext
  apply asepJ1PathExt
  intro k t
  change f k (asepJ1IntegerHorizon m*(asepJ1PrefixTime (asepJ1HorizonFraction n m h) t).val.toNNReal)=f k (asepJ1IntegerHorizon n*t.val.toNNReal)
  rw [asepJ1HorizonFractionTime]
def asepJ1GlobalFunctionToInfinite (f:Fin 2→NNReal→ℝ)(hf:asepJ1GlobalCadlag f):ASEPJ1InfiniteCadlagPath:=
  ⟨asepJ1GlobalFunctionFamily f hf,asepJ1GlobalFunctionFamilyConsistent f hf⟩
theorem asepJ1GlobalFunctionToInfiniteEval (f:Fin 2→NNReal→ℝ)(hf:asepJ1GlobalCadlag f):
    asepJ1InfiniteEval (asepJ1GlobalFunctionToInfinite f hf)=f:=by
  funext k T
  let n:=⌈(T:ℝ)⌉₊
  rw [asepJ1InfiniteEvalAtHorizon _ k T n (asepJ1CeilHorizonBound T)]
  change f k (asepJ1IntegerHorizon n*(asepJ1NormalizeHorizonTime T n (asepJ1CeilHorizonBound T)).val.toNNReal)=f k T
  rw [asepJ1NormalizeHorizonTimeEval]
def asepJ1InfiniteCadlagEquiv:ASEPJ1InfiniteCadlagPath≃{f:Fin 2→NNReal→ℝ//asepJ1GlobalCadlag f} where
  toFun x:=⟨asepJ1InfiniteEval x,asepJ1InfiniteEvalCadlag x⟩
  invFun f:=asepJ1GlobalFunctionToInfinite f.val f.property
  left_inv x:=asepJ1InfiniteEvalInjective (asepJ1GlobalFunctionToInfiniteEval (asepJ1InfiniteEval x) (asepJ1InfiniteEvalCadlag x))
  right_inv f:=Subtype.ext (asepJ1GlobalFunctionToInfiniteEval f.val f.property)
#print axioms asepJ1GlobalRestrictionCadlag
#print axioms asepJ1GlobalFunctionFamilyConsistent
#print axioms asepJ1GlobalFunctionToInfiniteEval
#print axioms asepJ1InfiniteCadlagEquiv
end
end ASEPTwoPin
