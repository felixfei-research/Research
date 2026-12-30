import ASEP1DLabStationaryLaw
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def particleLabWeightedMean (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ) (F:(ℤ→Bool)→ℝ) (t:NNReal):ℝ:=
  ∫a,g a*F (actualLabOccupation S a t) ∂pathLaw S ρ hρ hρ1 p hp
theorem particleLabWeightedMean_measurable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ) (hg:Measurable g) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    Measurable (particleLabWeightedMean S ρ hρ hρ1 p hp g F):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let f:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)=>g a*F (actualLabOccupation S a t)
  have hf:Measurable (Function.uncurry f):=(hg.comp measurable_fst).mul (hF.comp (actualLabOccupation_jointMeasurable S))
  exact (StronglyMeasurable.integral_prod_left (μ:=pathLaw S ρ hρ hρ1 p hp) hf.stronglyMeasurable).measurable
theorem particleLabWeightedMean_bound (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ) (K:ℝ) (hK:0≤K) (hg:∀a,|g a|≤K)
    (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (t:NNReal):
    |particleLabWeightedMean S ρ hρ hρ1 p hp g F t|≤K*C:=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  unfold particleLabWeightedMean
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ:=pathLaw S ρ hρ hρ1 p hp) (f:=fun a=>g a*F (actualLabOccupation S a t)) (C:=K*C)
    (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul (hg a) (hC _) (abs_nonneg _) hK)
theorem particleLabCylinder_adapted_Dynkin (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    (∫a in B,F (actualLabOccupation S a t)-F (actualLabOccupation S a s)-(∫v in (s:ℝ)..(t:ℝ),labEnvGenerator S p R L F (actualLabOccupation S a v.toNNReal)) ∂pathLaw S ρ hρ hρ1 p hp)=0:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let G:=labEnvGenerator S p R L F
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have H:=actualLabCylinder_Dynkin S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s t hst B hB
  simp_rw [labTransformedGenerator_id] at H
  unfold actualLabCylinder at H
  have hI(v:NNReal):Integrable (fun a=>F (actualLabOccupation S a v)) μ:=by
    exact Integrable.of_bound (hM.comp (labOccupation_measurable S v)).stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hC _)
  let A:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  have hJ:Integrable (fun a=>∫v in (s:ℝ)..(t:ℝ),G (actualLabOccupation S a v.toNNReal)) μ:=by
    apply Integrable.of_bound (jointlyMeasurable_intervalIntegral (fun a v=>G (actualLabOccupation S a v)) ((labEnvGenerator_measurable S p R L F hM).comp (actualLabOccupation_jointMeasurable S)) s t hst).stronglyMeasurable.aestronglyMeasurable (A*|(t:ℝ)-(s:ℝ)|)
    exact Eventually.of_forall fun a=>intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv=>by simpa [Real.norm_eq_abs,A,G] using labEnvGenerator_bound S p hp R L hR hL F C hC (actualLabOccupation S a v.toNNReal))
  change (∫a in B,((fun a=>F (actualLabOccupation S a t))-(fun a=>F (actualLabOccupation S a s))) a-(∫v in (s:ℝ)..(t:ℝ),G (actualLabOccupation S a v.toNNReal)) ∂μ)=0
  rw [integral_sub ((hI t).sub (hI s)).integrableOn hJ.integrableOn]
  exact sub_eq_zero.mpr H
#print axioms particleLabWeightedMean_measurable
#print axioms particleLabWeightedMean_bound
#print axioms particleLabCylinder_adapted_Dynkin
end
end ASEP1D
