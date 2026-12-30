import ASEP1DLabProductInvariant
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def particleLabMean (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (F:(ℤ→Bool)→ℝ) (t:NNReal):ℝ:=
  ∫a,F (actualLabOccupation S a t) ∂pathLaw S ρ hρ hρ1 p hp
theorem particleLabMean_measurable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    Measurable (particleLabMean S ρ hρ hρ1 p hp F):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let g:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)=>F (actualLabOccupation S a t)
  have hg:Measurable (Function.uncurry g):=hF.comp (actualLabOccupation_jointMeasurable S)
  exact (StronglyMeasurable.integral_prod_left (μ:=pathLaw S ρ hρ hρ1 p hp) hg.stronglyMeasurable).measurable
theorem particleLabMean_bound (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (t:NNReal):
    |particleLabMean S ρ hρ hρ1 p hp F t|≤C:=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  unfold particleLabMean
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ:=pathLaw S ρ hρ hρ1 p hp) (f:=fun a=>F (actualLabOccupation S a t)) (C:=C) (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hC _)
theorem particleLabMean_Dynkin (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t):
    particleLabMean S ρ hρ hρ1 p hp F t-particleLabMean S ρ hρ hρ1 p hp F s=
      ∫v in (s:ℝ)..(t:ℝ),particleLabMean S ρ hρ hρ1 p hp (labEnvGenerator S p R L F) v.toNNReal:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let G:=labEnvGenerator S p R L F
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have H:=actualLabCylinder_Dynkin S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s t hst Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at H
  simp_rw [labTransformedGenerator_id] at H
  unfold actualLabCylinder at H
  have hI(v:NNReal):Integrable (fun a=>F (actualLabOccupation S a v)) μ:=by
    apply Integrable.of_bound (hM.comp (labOccupation_measurable S v)).stronglyMeasurable.aestronglyMeasurable C
    exact Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hC _
  rw [integral_sub (hI t) (hI s)] at H
  let ν:=volume.restrict (Ioc (s:ℝ) (t:ℝ))
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  let g:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:ℝ)=>G (actualLabOccupation S a v.toNNReal)
  have hg:Measurable (Function.uncurry g):=by
    have Hm:Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>(q.1,q.2.toNNReal)):=measurable_fst.prodMk ((show Measurable Real.toNNReal by fun_prop).comp measurable_snd)
    have hg0:Measurable (fun q:PathTime S=>G (actualLabOccupation S q.1 q.2)):=(labEnvGenerator_measurable S p R L F hM).comp (actualLabOccupation_jointMeasurable S)
    change Measurable ((fun q:PathTime S=>G (actualLabOccupation S q.1 q.2)) ∘ (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>(q.1,q.2.toNNReal)))
    exact hg0.comp Hm
  have hJ:Integrable (Function.uncurry g) (μ.prod ν):=by
    apply Integrable.of_bound hg.stronglyMeasurable.aestronglyMeasurable ((∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C))
    exact Eventually.of_forall fun q=>by rw [Real.norm_eq_abs];exact labEnvGenerator_bound S p hp R L hR hL F C hC _
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)] at H ⊢
  change _ = ∫v,∫a,g a v ∂μ ∂ν
  rw [←integral_integral_swap hJ]
  exact H
#print axioms particleLabMean_measurable
#print axioms particleLabMean_bound
#print axioms particleLabMean_Dynkin
end
end ASEP1D
