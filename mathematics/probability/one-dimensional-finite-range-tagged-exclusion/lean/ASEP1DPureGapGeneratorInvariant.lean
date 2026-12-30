import ASEP1DPureGapGenerator
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem pureGapGenerator_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ)
    (C:ℝ) (hC:∀g,|F g|≤C) (g:ℤ→ℕ):
    |pureGapGenerator S p L V F g|≤(∑z∈S,p z)*(V.card*(2*(2*L+1).toNat):ℕ)*(2*C):=orderGapGenerator_bound S p hp L V F C hC _
theorem pureGapGenerator_invariant (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ)
    (hF:gapCylinderSupport V F) (hM:Measurable F) (C:ℝ) (hC:∀g,|F g|≤C):
    (∫g,pureGapGenerator S p L V F g ∂gapIntegerMeasure ρ hρ hρ1)=0:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let ν:=gapIntegerMeasure ρ hρ hρ1
  let G:=pureGapGenerator S p L V F
  let A:=actualAmbientGapAdapted S
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hA(t:NNReal):Measurable (A t):=
    gapSequence_measurable.comp ((actualAmbientOrderEnvAdapted_measurable S t).mono (asepFiniteRangeMarkedNaturalPastLE _ t) le_rfl)
  have hmap(t:NNReal):Measure.map (A t) μ=ν:=actualAmbientGap_stationary S hS ρ hρ hρ1 p hp hpos t
  have hGM:Measurable G:=pureGapGenerator_measurable S p L V F hM
  have E:=actualPureGapCylinder_Dynkin S hS ρ hρ hρ1 p hp hpos L hL hZ V F hF hM C hC 0 1 (by norm_num) Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at E
  change (∫a,F (A 1 a) ∂μ)-(∫a,F (A 0 a) ∂μ)=∫a,(∫v in (0:ℝ)..1,G (A v.toNNReal a)) ∂μ at E
  rw [←integral_map (hA 1).aemeasurable hM.aestronglyMeasurable,←integral_map (hA 0).aemeasurable hM.aestronglyMeasurable,hmap 1,hmap 0,sub_self] at E
  let νtime:=volume.restrict (Ioc (0:ℝ) 1)
  haveI:IsFiniteMeasure νtime:=by unfold νtime;infer_instance
  let q:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:ℝ)=>G (A v.toNNReal a)
  have hQ0:Measurable (Function.uncurry q):=by
    have hm:Measurable (fun x:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>((x.1,x.2.toNNReal):PathTime S)):=measurable_fst.prodMk ((show Measurable Real.toNNReal by fun_prop).comp measurable_snd)
    have hq0:Measurable (fun x:PathTime S=>G (A x.2 x.1)):=hGM.comp (gapSequence_measurable.comp (actualAmbientOrderEnvAdapted_jointMeasurable S))
    have H:=hq0.comp hm
    exact H
  have hQ:Integrable (Function.uncurry q) (μ.prod νtime):=by
    apply Integrable.of_bound hQ0.stronglyMeasurable.aestronglyMeasurable ((∑z∈S,p z)*(V.card*(2*(2*L+1).toNat):ℕ)*(2*C))
    exact Eventually.of_forall fun x=>by rw [Real.norm_eq_abs];exact pureGapGenerator_bound S p hp L V F C hC _
  simp_rw [intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤1)] at E
  change 0=∫a,∫v,q a v ∂νtime ∂μ at E
  rw [integral_integral_swap hQ] at E
  have hE(v:ℝ):(∫a,q a v ∂μ)=∫g,G g ∂ν:=by
    change (∫a,G (A v.toNNReal a) ∂μ)=_
    rw [←integral_map (hA _).aemeasurable hGM.aestronglyMeasurable,hmap]
  simp_rw [hE,integral_const] at E
  simp [νtime,Measure.real,Measure.restrict_apply MeasurableSet.univ,Real.volume_Ioc] at E
  exact E.symm
#print axioms pureGapGenerator_bound
#print axioms pureGapGenerator_invariant
end
end ASEP1D
