import ASEPFiniteRangeIntervalObservableIntegral
open scoped NNReal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem asepFiniteRangeReversedIntervalObservableFixedAE (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (r:NNReal) (v:ℝ) (hv:0≤v) (hvr:v≤r):
    let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      actualPalmIntervalObservable F r (asepFiniteRangeMarkedEnvReversedIntervalPath D r a) v=asepFiniteRangeMarkedEnvRealObs D F a ((r:ℝ)-v).toNNReal:=by
  dsimp only
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let ν:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _)
  have hV:v.toNNReal≤r:=by
    change (v.toNNReal:ℝ)≤(r:ℝ)
    rw [Real.coe_toNNReal _ hv];exact hvr
  let E:=fun b:ActualPalmIntervalPath r=>actualPalmIntervalObservable F r b v=
    (F.1 (actualPalmIntervalEval r v.toNNReal hV b)).re
  have hP:Measurable (fun b:ActualPalmIntervalPath r=>(b,v)):=measurable_id.prodMk measurable_const
  have hA:Measurable (fun b:ActualPalmIntervalPath r=>actualPalmIntervalObservable F r b v):=by
    change Measurable ((Function.uncurry (actualPalmIntervalObservable F r)) ∘ (fun b:ActualPalmIntervalPath r=>(b,v)))
    exact (actualPalmIntervalObservableMeasurable F r).comp hP
  have hB:Measurable (fun b:ActualPalmIntervalPath r=>(F.1 (actualPalmIntervalEval r v.toNNReal hV b)).re):=Complex.continuous_re.measurable.comp ((actualPalmSupObservableMeasurable F).comp (actualPalmIntervalEvalMeasurable _ _ _))
  have hE:MeasurableSet {b|E b}:=measurableSet_eq_fun hA hB
  have H:∀ᵐa ∂ν,E (asepFiniteRangeMarkedEnvIntervalPath D r a):=by
    filter_upwards [asepFiniteRangeActualIntervalObservableExactAE D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _) V g r] with a ha
    exact ha v hv hvr
  have HM:∀ᵐb ∂Measure.map (asepFiniteRangeMarkedEnvIntervalPath D r) ν,E b:=
    (ae_map_iff (asepFiniteRangeMarkedEnvIntervalPathMeasurable D r).aemeasurable hE).mpr H
  rw [←asepFiniteRangeMarkedEnvIntervalTimeReversal D hD hSym ρ hρ hρ1 p hp hpos r] at HM
  have Hrev:∀ᵐa ∂μ,E (asepFiniteRangeMarkedEnvReversedIntervalPath D r a):=
    (ae_map_iff (asepFiniteRangeMarkedEnvReversedIntervalPathMeasurable D r).aemeasurable hE).mp HM
  have ht:r-v.toNNReal=((r:ℝ)-v).toNNReal:=by
    apply NNReal.eq
    rw [NNReal.coe_sub hV,Real.coe_toNNReal _ hv,Real.coe_toNNReal _ (sub_nonneg.mpr hvr)]
  filter_upwards [Hrev] with a ha
  change actualPalmIntervalObservable F r (asepFiniteRangeMarkedEnvReversedIntervalPath D r a) v=asepFiniteRangeMarkedEnvRealObs D F a ((r:ℝ)-v).toNNReal
  change actualPalmIntervalObservable F r (asepFiniteRangeMarkedEnvReversedIntervalPath D r a) v=asepFiniteRangeMarkedEnvRealObs D F a (r-v.toNNReal) at ha
  simpa only [ht] using ha

theorem asepFiniteRangeActualIntervalObservableIntegralExactAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (r s:NNReal) (hs:s≤r):
    let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      actualPalmIntervalObservableIntegral F r s (asepFiniteRangeMarkedEnvIntervalPath D r a)=
        ∫v in 0..(s:ℝ),asepFiniteRangeMarkedEnvRealObs D F a v.toNNReal:=by
  dsimp only
  filter_upwards [asepFiniteRangeActualIntervalObservableExactAE D ρ hρ hρ1 p hp V g r] with a ha
  unfold actualPalmIntervalObservableIntegral
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le (show 0≤(s:ℝ) from s.2)] at hv
  exact ha v hv.1 (hv.2.trans (by exact_mod_cast hs))

theorem asepFiniteRangeReversedIntervalObservableIntegralExactAE (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (r s:NNReal) (hs:s≤r):
    let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      actualPalmIntervalObservableIntegral F r s (asepFiniteRangeMarkedEnvReversedIntervalPath D r a)=
        ∫v in ((r:ℝ)-(s:ℝ))..(r:ℝ),asepFiniteRangeMarkedEnvRealObs D F a v.toNNReal:=by
  dsimp only
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let E:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun v:ℝ=>actualPalmIntervalObservable F r (asepFiniteRangeMarkedEnvReversedIntervalPath D r a) v=
    asepFiniteRangeMarkedEnvRealObs D F a ((r:ℝ)-v).toNNReal
  have hP:Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>(asepFiniteRangeMarkedEnvReversedIntervalPath D r z.1,z.2)):=
    ((asepFiniteRangeMarkedEnvReversedIntervalPathMeasurable D r).comp measurable_fst).prodMk measurable_snd
  have hQ:Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>(z.1,(r:ℝ)-z.2)):=measurable_fst.prodMk (measurable_const.sub measurable_snd)
  have hA:Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>actualPalmIntervalObservable F r (asepFiniteRangeMarkedEnvReversedIntervalPath D r z.1) z.2):=by
    change Measurable ((Function.uncurry (actualPalmIntervalObservable F r)) ∘ (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>(asepFiniteRangeMarkedEnvReversedIntervalPath D r z.1,z.2)))
    exact (actualPalmIntervalObservableMeasurable F r).comp hP
  have hB:Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>asepFiniteRangeMarkedEnvRealObs D F z.1 ((r:ℝ)-z.2).toNNReal):=by
    change Measurable ((fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>asepFiniteRangeMarkedEnvRealObs D F z.1 z.2.toNNReal) ∘ (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>(z.1,(r:ℝ)-z.2)))
    exact (asepFiniteRangeMarkedEnvRealObsJointMeasurable D F).comp hQ
  have hE:MeasurableSet {z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ|E z.1 z.2}:=measurableSet_eq_fun hA hB
  have H:∀ᵐv ∂volume.restrict (Ioc 0 (s:ℝ)),∀ᵐa ∂μ,E a v:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=(s:ℝ)))] with v hv
    exact asepFiniteRangeReversedIntervalObservableFixedAE D hD hSym ρ hρ hρ1 p hp hpos V g r v hv.1.le (hv.2.trans (by exact_mod_cast hs))
  have H':∀ᵐa ∂μ,∀ᵐv ∂volume.restrict (Ioc 0 (s:ℝ)),E a v:=(Measure.ae_ae_comm hE).mpr H
  filter_upwards [H'] with a ha
  change actualPalmIntervalObservableIntegral F r s (asepFiniteRangeMarkedEnvReversedIntervalPath D r a)=_
  unfold actualPalmIntervalObservableIntegral
  calc
    _=∫v in 0..(s:ℝ),asepFiniteRangeMarkedEnvRealObs D F a ((r:ℝ)-v).toNNReal:=by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le (show 0≤(s:ℝ) from s.2)]
      exact (ae_restrict_iff' measurableSet_Ioc).mp ha
    _=_:=by simpa only [sub_zero] using (intervalIntegral.integral_comp_sub_left (fun v=>asepFiniteRangeMarkedEnvRealObs D F a v.toNNReal) (r:ℝ) (a:=0) (b:=(s:ℝ)))

#print axioms asepFiniteRangeReversedIntervalObservableFixedAE
#print axioms asepFiniteRangeActualIntervalObservableIntegralExactAE
#print axioms asepFiniteRangeReversedIntervalObservableIntegralExactAE
end
end ASEPTwoPin
