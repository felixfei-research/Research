import ASEPActualPalmSiteFlipBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmRealTimeFlipEvent (s t:ℝ) (x:Site):Set ActualPalmRealTimePath:={a|a (s,x)≠a (t,x)}

theorem actualMeasurableBoolNe {A:Type*} [MeasurableSpace A] (f g:A→Bool) (hf:Measurable f) (hg:Measurable g):
    MeasurableSet {a|f a≠g a}:=by
  have he:{a|f a≠g a}=(f ⁻¹' {true}∩g ⁻¹' {false})∪(f ⁻¹' {false}∩g ⁻¹' {true}):=by
    ext a
    cases Hf:f a <;> cases Hg:g a <;> simp [Hf,Hg]
  rw [he]
  exact ((hf (measurableSet_singleton _)).inter (hg (measurableSet_singleton _))).union
    ((hf (measurableSet_singleton _)).inter (hg (measurableSet_singleton _)))

theorem actualPalmRealTimeFlipMeasurable (s t:ℝ) (x:Site):
    MeasurableSet (actualPalmRealTimeFlipEvent s t x):=
  actualMeasurableBoolNe _ _ (measurable_pi_apply (s,x)) (measurable_pi_apply (t,x))

theorem actualPalmRealTimeFlipBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (x:Site):
    ∃C:ℝ,0≤C∧∀s t:ℝ,s≤t→t-s≤1→
      actualPalmRealTimeMeasure ρ hρ hρ1 p hp (actualPalmRealTimeFlipEvent s t x)≤ENNReal.ofReal (C*(t-s)):=by
  obtain ⟨C,hC,H⟩:=actualPalmSiteFlipBound ρ hρ hρ1 p hp hpos x
  refine ⟨C,hC,?_⟩
  intro s t hst ht1
  rcases hst.eq_or_lt with rfl|hst
  · unfold actualPalmRealTimeFlipEvent
    simp
  let A:Set (ActualPalmConfig×ActualPalmConfig):={a|a.1 x≠a.2 x}
  let f:=fun a:ActualPalmRealTimePath=>(fun x:Site=>a (s,x),fun x:Site=>a (t,x))
  have hf:Measurable f:=(measurable_pi_lambda _ fun x=>measurable_pi_apply _).prodMk (measurable_pi_lambda _ fun x=>measurable_pi_apply _)
  have hA:MeasurableSet A:=actualMeasurableBoolNe _ _ ((measurable_pi_apply x).comp measurable_fst) ((measurable_pi_apply x).comp measurable_snd)
  have he:actualPalmRealTimeFlipEvent s t x=f ⁻¹' A:=rfl
  haveI:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  rw [he,←Measure.map_apply hf hA,actualPalmRealTimeStrictPair ρ hρ hρ1 p hp s t hst,Measure.compProd_apply hA]
  calc
    _≤∫⁻η,ENNReal.ofReal (C*(t-s)) ∂actualPalmBernoulliMeasure ρ hρ hρ1:=by
      apply lintegral_mono
      intro η
      change actualPalmTransitionMeasure ρ hρ hρ1 p hp (t-s) (sub_nonneg.mpr hst.le) η {ξ|η x≠ξ x}≤_
      have he:{ξ:ActualPalmConfig|η x≠ξ x}={ξ|ξ x≠η x}:=by ext ξ;exact ne_comm
      rw [he]
      exact H (t-s) (sub_nonneg.mpr hst.le) ht1 η
    _=_:=by simp

#print axioms actualMeasurableBoolNe
#print axioms actualPalmRealTimeFlipMeasurable
#print axioms actualPalmRealTimeFlipBound
end
end ASEPTwoPin
