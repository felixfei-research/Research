import ASEPGenericJ1CadlagMetric
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepJ1FiniteCountCadlag {I:Type*}[Fintype I](c:I→ℝ→ℕ)(w:Fin 2→I→ℝ)(b:Fin 2→ℝ)
    (hR:∀i,∀t∈Set.Icc (0:ℝ) 1,∃u>t,∀v,t≤v→v<u→c i v=c i t)
    (hL:∀i,∀t∈Set.Icc (0:ℝ) 1,0<t→∃u<t,∃d:ℕ,∀v,u<v→v<t→c i v=d):
    asepJ1Cadlag (asepJ1FiniteCountPath c w b):=by
  constructor
  · intro k t
    have H(i:I):Tendsto (fun v:ASEPBrownianInterval=>(c i v.val:ℝ)) (𝓝[Set.Ici t] t) (𝓝 (c i t.val:ℝ)):=by
      obtain ⟨u,hu,he⟩:=hR i t.val t.property
      have h1:∀ᶠv:ASEPBrownianInterval in 𝓝[Set.Ici t] t,v.val<u:=(continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds hu)
      have h2:∀ᶠv:ASEPBrownianInterval in 𝓝[Set.Ici t] t,t≤v:=self_mem_nhdsWithin
      exact tendsto_const_nhds.congr' ((h1.and h2).mono fun v hv=>by change (c i t.val:ℝ)=(c i v.val:ℝ);rw [he v.val hv.2 hv.1])
    have hsum:Tendsto (fun v:ASEPBrownianInterval=>∑i:I,w k i*(c i v.val:ℝ)) (𝓝[Set.Ici t] t) (𝓝 (∑i:I,w k i*(c i t.val:ℝ))):=
      tendsto_finset_sum _ fun i _=>(H i).const_mul _
    exact hsum.sub ((continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul (b k))
  · intro k t
    by_cases ht:0<t.val
    · choose u hu d hd using fun i:I=>hL i t.val t.property ht
      have H(i:I):Tendsto (fun v:ASEPBrownianInterval=>(c i v.val:ℝ)) (𝓝[Set.Iio t] t) (𝓝 (d i:ℝ)):=by
        have h1:∀ᶠv:ASEPBrownianInterval in 𝓝[Set.Iio t] t,u i<v.val:=(continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (eventually_gt_nhds (hu i))
        have h2:∀ᶠv:ASEPBrownianInterval in 𝓝[Set.Iio t] t,v<t:=self_mem_nhdsWithin
        exact tendsto_const_nhds.congr' ((h1.and h2).mono fun v hv=>by change (d i:ℝ)=(c i v.val:ℝ);rw [hd i v.val hv.1 hv.2])
      refine ⟨(∑i:I,w k i*(d i:ℝ))-b k*t.val,?_⟩
      have hsum:Tendsto (fun v:ASEPBrownianInterval=>∑i:I,w k i*(c i v.val:ℝ)) (𝓝[Set.Iio t] t) (𝓝 (∑i:I,w k i*(d i:ℝ))):=
        tendsto_finset_sum _ fun i _=>(H i).const_mul _
      exact hsum.sub ((continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul (b k))
    · refine ⟨0,?_⟩
      have h0:t=(⊥:ASEPBrownianInterval):=Subtype.ext (le_antisymm (le_of_not_gt ht) t.property.1)
      rw [h0,Set.Iio_bot,nhdsWithin_empty]
      exact tendsto_bot
theorem asepJ1ContinuousPathCadlag (x:ASEPBrownianVectorPath):asepJ1Cadlag (asepJ1ContinuousPath x):=by
  constructor
  · intro k t;exact (asepContinuousVectorEvalTimeContinuous x k).continuousAt.continuousWithinAt
  · intro k t
    exact ⟨asepContinuousVectorEval x k t,tendsto_nhdsWithin_of_tendsto_nhds (asepContinuousVectorEvalTimeContinuous x k).continuousAt.tendsto⟩
#print axioms asepJ1FiniteCountCadlag
#print axioms asepJ1ContinuousPathCadlag
end
end ASEPTwoPin
