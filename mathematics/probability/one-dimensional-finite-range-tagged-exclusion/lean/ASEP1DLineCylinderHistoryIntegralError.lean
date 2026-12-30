import ASEP1DGenericHistoryIntegralError
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem lineCylinder_history_integral_error (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace)
    (C:ℝ) (hC:∀η,|(lineGeneratorLinear m S hS p hp L hL hZ F).1 η|≤C)
    (s d:NNReal) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    |(∫a in B,(∫v in (s:ℝ)..((s+d:NNReal):ℝ),F.1 (lineObserved m S a v.toNNReal))∂pathLaw S ρ hρ hρ1 p hp)-
      (∫a in B,(d:ℝ)*F.1 (lineObserved m S a s)∂pathLaw S ρ hρ hρ1 p hp)|≤C*(d:ℝ)^2:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let f:=fun a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)=>fun v:ℝ=>F.1 (lineObserved m S a (s+v.toNNReal))
  have hN:Measurable Real.toNNReal:=by fun_prop
  have hShift:Measurable (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>(z.1,s+z.2.toNNReal)):=measurable_fst.prodMk (measurable_const.add (hN.comp measurable_snd))
  have hObs:Measurable (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>lineObserved m S z.1 (s+z.2.toNNReal)):=by
    change Measurable ((Function.uncurry (lineObserved m S)) ∘ (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>(z.1,s+z.2.toNNReal)))
    exact (lineObserved_jointMeasurable m S).comp hShift
  have hF:Measurable (F.1:(ℤ→Bool)→ℝ):=F.2.1
  have hf:Measurable (Function.uncurry f):=by
    change Measurable (F.1 ∘ (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>lineObserved m S z.1 (s+z.2.toNNReal)))
    exact hF.comp hObs
  obtain ⟨K,hK⟩:=F.2.2.1
  have hC0:0≤C:=(abs_nonneg _).trans (hC default)
  have he:∀a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S),(∫v in (s:ℝ)..((s+d:NNReal):ℝ),F.1 (lineObserved m S a v.toNNReal))=∫v in 0..(d:ℝ),f a v:=
    fun a=>(shiftedTime_integral (fun t=>F.1 (lineObserved m S a t)) s d).symm
  have hf0:∀a,f a 0=F.1 (lineObserved m S a s):=by intro a;unfold f;simp
  have hBound:∀a v,|f a v|≤K:=fun a v=>hK (lineObserved m S a (s+v.toNNReal))
  have hChange:∀v∈Ioc (0:ℝ) (d:ℝ),|(∫a in B,f a v∂μ)-(∫a in B,f a 0∂μ)|≤C*v:=by
    intro v hv
    have E:=lineCylinder_history_change_bound m S hS ρ hρ hρ1 p hp hpos L hL hZ F C hC s v.toNNReal B hB
    rw [Real.coe_toNNReal _ hv.1.le] at E
    have hfe:(fun a=>f a 0)=(fun a=>F.1 (lineObserved m S a s)):=funext hf0
    rw [hfe]
    exact E
  have H:=genericHistoryIntegralError μ B f hf K C (d:ℝ) d.2 hC0 hBound hChange
  have heq:(fun a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)=>(∫v in (s:ℝ)..((s+d:NNReal):ℝ),F.1 (lineObserved m S a v.toNNReal)))=(fun a=>∫v in 0..(d:ℝ),f a v):=funext he
  rw [heq]
  have harg:(fun a=>(d:ℝ)*f a 0)=(fun a=>(d:ℝ)*F.1 (lineObserved m S a s)):=funext fun a=>congrArg ((d:ℝ)*·) (hf0 a)
  rw [←harg]
  exact H
#print axioms lineCylinder_history_integral_error
end
end ASEP1D
