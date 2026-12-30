import ASEPGenericJ1CadlagRegulated
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepJ1CadlagMeasurableOfCoordinates {Ω:Type*}[MeasurableSpace Ω](x:Ω→ASEPJ1CadlagPath)
    (h:∀k t,Measurable (fun z=>(x z).val.eval k t)):Measurable x:=by
  have H:Measurable (fun z=>(x z).val):=by
    apply measurable_of_tendsto_metrizable (f:=fun n z=>asepJ1FloorStep n (x z).val)
    · intro n;exact asepJ1FloorStepMeasurable _ h n
    · rw [tendsto_pi_nhds]
      exact fun z=>asepJ1CadlagDyadicStepLimit (x z)
  exact H.subtype_mk
theorem asepJ1CadlagMeasurableIffCoordinates {Ω:Type*}[MeasurableSpace Ω](x:Ω→ASEPJ1CadlagPath):
    Measurable x↔∀k t,Measurable (fun z=>(x z).val.eval k t):=
  ⟨fun h k t=>(asepJ1CadlagEvalMeasurable k t).comp h,asepJ1CadlagMeasurableOfCoordinates x⟩
def asepJ1PrefixTime (s:ASEPBrownianInterval)(t:ASEPBrownianInterval):ASEPBrownianInterval:=
  ⟨(s:ℝ)*(t:ℝ),⟨mul_nonneg s.property.1 t.property.1,mul_le_one₀ s.property.2 t.property.1 t.property.2⟩⟩
theorem asepJ1PrefixTimeContinuous (s:ASEPBrownianInterval):Continuous (asepJ1PrefixTime s):=
  (continuous_const.mul continuous_subtype_val).subtype_mk _
theorem asepJ1TimeSubintervalCadlag (s:ASEPBrownianInterval)(x:ASEPJ1CadlagPath):asepJ1Cadlag (asepJ1TimeSubinterval s x.val):=by
  by_cases hs:(s:ℝ)=0
  · have H:asepJ1TimeSubinterval s x.val=⟨fun k _=>x.val.eval k ⊥⟩:=by
      unfold asepJ1TimeSubinterval
      congr 1
      funext k t
      apply congrArg (x.val.eval k)
      apply Subtype.ext
      change (s:ℝ)*(t:ℝ)=0
      rw [hs,zero_mul]
    rw [H]
    exact ⟨fun k t=>continuousWithinAt_const,fun k t=>⟨x.val.eval k ⊥,tendsto_const_nhds⟩⟩
  · have hpos:0<(s:ℝ):=lt_of_le_of_ne s.property.1 (Ne.symm hs)
    have hm:StrictMono (asepJ1PrefixTime s):=by
      intro u v huv
      change (s:ℝ)*(u:ℝ)<(s:ℝ)*(v:ℝ)
      exact mul_lt_mul_of_pos_left huv hpos
    constructor
    · intro k t
      have H:Tendsto (asepJ1PrefixTime s) (𝓝[Set.Ici t] t) (𝓝[Set.Ici (asepJ1PrefixTime s t)] (asepJ1PrefixTime s t)):=by
        apply tendsto_nhdsWithin_iff.mpr
        exact ⟨(asepJ1PrefixTimeContinuous s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,(show ∀ᶠu in 𝓝[Set.Ici t] t,u∈Set.Ici t from self_mem_nhdsWithin).mono (fun u hu=>hm.monotone hu)⟩
      exact (show Tendsto (x.val.eval k) (𝓝[Set.Ici (asepJ1PrefixTime s t)] (asepJ1PrefixTime s t)) (𝓝 (x.val.eval k (asepJ1PrefixTime s t))) from x.property.1 k _).comp H
    · intro k t
      obtain ⟨a,ha⟩:=x.property.2 k (asepJ1PrefixTime s t)
      refine ⟨a,?_⟩
      have H:Tendsto (asepJ1PrefixTime s) (𝓝[Set.Iio t] t) (𝓝[Set.Iio (asepJ1PrefixTime s t)] (asepJ1PrefixTime s t)):=by
        apply tendsto_nhdsWithin_iff.mpr
        exact ⟨(asepJ1PrefixTimeContinuous s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,(show ∀ᶠu in 𝓝[Set.Iio t] t,u∈Set.Iio t from self_mem_nhdsWithin).mono (fun u hu=>hm hu)⟩
      exact ha.comp H
def asepJ1CadlagPrefix (s:ASEPBrownianInterval)(x:ASEPJ1CadlagPath):ASEPJ1CadlagPath:=⟨asepJ1TimeSubinterval s x.val,asepJ1TimeSubintervalCadlag s x⟩
theorem asepJ1CadlagPrefixMeasurable (s:ASEPBrownianInterval):Measurable (asepJ1CadlagPrefix s):=by
  apply asepJ1CadlagMeasurableOfCoordinates
  intro k t
  exact asepJ1CadlagEvalMeasurable k (asepJ1PrefixTime s t)
theorem asepJ1CadlagPrefixContinuousAt (s:ASEPBrownianInterval)(y:ASEPJ1CadlagPath)(hy:∀k,Continuous (y.val.eval k)):
    ContinuousAt (asepJ1CadlagPrefix s) y:=by
  apply tendsto_subtype_rng.mpr
  exact (asepJ1TimeSubintervalContinuousAt s y.val hy).comp continuous_subtype_val.continuousAt
#print axioms asepJ1CadlagMeasurableOfCoordinates
#print axioms asepJ1CadlagMeasurableIffCoordinates
#print axioms asepJ1TimeSubintervalCadlag
#print axioms asepJ1CadlagPrefixMeasurable
#print axioms asepJ1CadlagPrefixContinuousAt
end
end ASEPTwoPin
