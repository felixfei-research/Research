import ASEPFiniteRangePhysicalInfiniteEvaluation
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
def asepJ1ClampTime (n:ℕ)(t:NNReal):ASEPBrownianInterval:=
  asepJ1NormalizeHorizonTime (min t (asepJ1IntegerHorizon n)) n (min_le_right _ _)
theorem asepJ1ClampTimeContinuous (n:ℕ):Continuous (asepJ1ClampTime n):=by
  apply Continuous.subtype_mk
  change Continuous (fun t:NNReal=>((min t (asepJ1IntegerHorizon n):NNReal):ℝ)/(asepJ1IntegerHorizon n:ℝ))
  exact (NNReal.continuous_coe.comp (continuous_id.min continuous_const)).div_const _
theorem asepJ1ClampTimeMonotone (n:ℕ):Monotone (asepJ1ClampTime n):=by
  intro a b hab
  change ((min a (asepJ1IntegerHorizon n):NNReal):ℝ)/(asepJ1IntegerHorizon n:ℝ)≤((min b (asepJ1IntegerHorizon n):NNReal):ℝ)/(asepJ1IntegerHorizon n:ℝ)
  exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_min_right _ hab) (asepJ1IntegerHorizon n).coe_nonneg
theorem asepJ1ClampTimeStrictBeforeHorizon (n:ℕ)(a b:NNReal)(hab:a<b)(hb:b≤asepJ1IntegerHorizon n):
    asepJ1ClampTime n a<asepJ1ClampTime n b:=by
  change ((min a (asepJ1IntegerHorizon n):NNReal):ℝ)/(asepJ1IntegerHorizon n:ℝ)<((min b (asepJ1IntegerHorizon n):NNReal):ℝ)/(asepJ1IntegerHorizon n:ℝ)
  rw [min_eq_left (hab.le.trans hb),min_eq_left hb]
  exact div_lt_div_of_pos_right (by exact_mod_cast hab) (by exact_mod_cast asepJ1IntegerHorizonPos n)
theorem asepJ1InfiniteEvalClamp (x:ASEPJ1InfiniteCadlagPath)(k:Fin 2)(n:ℕ)(t:NNReal)(h:t≤asepJ1IntegerHorizon n):
    asepJ1InfiniteEval x k t=(x.val.path n).val.eval k (asepJ1ClampTime n t):=by
  rw [asepJ1InfiniteEvalAtHorizon x k t n h]
  congr 1
  apply Subtype.ext
  change (t:ℝ)/(asepJ1IntegerHorizon n:ℝ)=((min t (asepJ1IntegerHorizon n):NNReal):ℝ)/(asepJ1IntegerHorizon n:ℝ)
  rw [min_eq_left h]
theorem asepJ1CeilHorizonStrict (T:NNReal):T<asepJ1IntegerHorizon ⌈(T:ℝ)⌉₊:=by
  have h: (T:ℝ)≤(⌈(T:ℝ)⌉₊:ℝ):=Nat.le_ceil _
  apply NNReal.coe_lt_coe.mp
  unfold asepJ1IntegerHorizon
  push_cast
  linarith
theorem asepJ1InfiniteEvalCadlag (x:ASEPJ1InfiniteCadlagPath)(k:Fin 2):
    (∀t:NNReal,ContinuousWithinAt (asepJ1InfiniteEval x k) (Set.Ici t) t)∧
      (∀t:NNReal,∃a:ℝ,Tendsto (asepJ1InfiniteEval x k) (𝓝[Set.Iio t] t) (𝓝 a)):=by
  constructor
  · intro t
    let n:=⌈(t:ℝ)⌉₊
    have ht:t<asepJ1IntegerHorizon n:=asepJ1CeilHorizonStrict t
    let c:=asepJ1ClampTime n
    have H:Tendsto c (𝓝[Set.Ici t] t) (𝓝[Set.Ici (c t)] (c t)):=by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨(asepJ1ClampTimeContinuous n).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        (show ∀ᶠu in 𝓝[Set.Ici t] t,u∈Set.Ici t from self_mem_nhdsWithin).mono (fun u hu=>asepJ1ClampTimeMonotone n hu)⟩
    have he:∀ᶠu in 𝓝[Set.Ici t] t,u<asepJ1IntegerHorizon n:=(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds
    change Tendsto (asepJ1InfiniteEval x k) (𝓝[Set.Ici t] t) (𝓝 (asepJ1InfiniteEval x k t))
    rw [asepJ1InfiniteEvalClamp x k n t ht.le]
    have hh:Tendsto ((x.val.path n).val.eval k) (𝓝[Set.Ici (c t)] (c t)) (𝓝 ((x.val.path n).val.eval k (c t))):=(x.val.path n).property.1 k _
    exact (hh.comp H).congr' (he.mono fun u hu=>(asepJ1InfiniteEvalClamp x k n u hu.le).symm)
  · intro t
    let n:=⌈(t:ℝ)⌉₊
    have ht:t<asepJ1IntegerHorizon n:=asepJ1CeilHorizonStrict t
    let c:=asepJ1ClampTime n
    obtain ⟨a,ha⟩:∃a:ℝ,Tendsto ((x.val.path n).val.eval k) (𝓝[Set.Iio (c t)] (c t)) (𝓝 a):=(x.val.path n).property.2 k _
    refine ⟨a,?_⟩
    have H:Tendsto c (𝓝[Set.Iio t] t) (𝓝[Set.Iio (c t)] (c t)):=by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨(asepJ1ClampTimeContinuous n).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        (show ∀ᶠu in 𝓝[Set.Iio t] t,u∈Set.Iio t from self_mem_nhdsWithin).mono (fun u hu=>asepJ1ClampTimeStrictBeforeHorizon n u t hu ht.le)⟩
    have he:∀ᶠu in 𝓝[Set.Iio t] t,u<asepJ1IntegerHorizon n:=(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds
    exact (ha.comp H).congr' (he.mono fun u hu=>(asepJ1InfiniteEvalClamp x k n u hu.le).symm)
#print axioms asepJ1ClampTimeContinuous
#print axioms asepJ1ClampTimeMonotone
#print axioms asepJ1ClampTimeStrictBeforeHorizon
#print axioms asepJ1InfiniteEvalClamp
#print axioms asepJ1CeilHorizonStrict
#print axioms asepJ1InfiniteEvalCadlag
end
end ASEPTwoPin
