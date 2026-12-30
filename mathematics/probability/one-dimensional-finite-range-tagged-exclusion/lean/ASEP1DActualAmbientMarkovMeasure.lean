import ASEP1DActualAmbientMarkovCylinder
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem lineCylinderFiniteMeasureExt (μ ν:Measure (ℤ→Bool)) [IsFiniteMeasure μ]
    (h:∀s,LineCylinderSet s→μ s=ν s):μ=ν:=by
  apply Measure.ext_of_generateFrom_of_iUnion {s|LineCylinderSet s} (fun _:ℕ=>univ) lineCylinderGenerate lineCylinderPiSystem
  · change (⋃_:ℕ,(univ:Set (ℤ→Bool)))=univ;ext η;simp
  · intro i;exact ⟨∅,fun _ _ _=>Iff.rfl⟩
  · intro i;exact measure_ne_top μ _
  · exact h
theorem actualAmbientMarkov_measure (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s t:NNReal) (hst:s≤t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    Measure.map (actualAmbientOrderEnvAdapted S t) ((pathLaw S ρ hρ hρ1 p hp).restrict B)=
    Measure.map (actualAmbientOrderEnvAdapted S t) ((pathLaw S ρ hρ hρ1 p hp).withDensity
      (fun a=>ENNReal.ofReal (@clippedConditional _ MeasurableSpace.pi (ambientCurrentSigma S s) (pathLaw S ρ hρ hρ1 p hp) B a))):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let c:=@clippedConditional _ MeasurableSpace.pi (ambientCurrentSigma S s) μ B
  let f:=actualAmbientOrderEnvAdapted S t
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hf:Measurable f:=(actualAmbientOrderEnvAdapted_measurable S t).mono (asepFiniteRangeMarkedNaturalPastLE _ t) le_rfl
  have hc:Measurable c:=(@clippedConditional_measurable _ MeasurableSpace.pi (ambientCurrentSigma S s) μ B).mono ((ambientCurrentSigma_lePast S s).trans (asepFiniteRangeMarkedNaturalPastLE _ s)) le_rfl
  have hB0:MeasurableSet B:=asepFiniteRangeMarkedNaturalPastLE _ s B hB
  have hcb:∀a,0≤c a∧c a≤1:=fun a=>@clippedConditional_bounds _ MeasurableSpace.pi (ambientCurrentSigma S s) μ B a
  haveI:IsFiniteMeasure (Measure.map f (μ.restrict B)):=Measure.isFiniteMeasure_map (μ.restrict B) f
  apply lineCylinderFiniteMeasureExt
  intro A hA
  have hMA:=lineCylinderSet_measurable A hA
  obtain ⟨V,hV⟩:=hA
  obtain ⟨n,hn⟩:=lineCylinderSupport_physical V A hV
  let F:=A.indicator (fun _=>(1:ℝ))
  have hF:orderPhysicalSupport (ambientRadius L n) F:=hn L hL
  have hMF:Measurable F:=measurable_const.indicator hMA
  have hC:∀η,|F η|≤1:=by intro η;unfold F;by_cases h:η∈A<;>simp [h]
  have H:=actualAmbientMarkov_cylinder S hS ρ hρ hρ1 p hp hpos L hL hZ s t hst B hB n F hF hMF 1 hC
  change (∫a in B,F (f a) ∂μ)=∫a,c a*F (f a) ∂μ at H
  have hE:F ∘ f=(f ⁻¹' A).indicator (fun _=>(1:ℝ)):=by ext a;unfold F;by_cases h:f a∈A<;>simp [h,Function.comp_apply]
  have hE1:(fun a=>c a*F (f a))=(f ⁻¹' A).indicator c:=by ext a;unfold F;by_cases h:f a∈A<;>simp [h]
  rw [show (fun a=>F (f a))=F ∘ f by rfl,hE,integral_indicator (hMA.preimage hf),integral_const,hE1,integral_indicator (hMA.preimage hf)] at H
  rw [smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Measure.restrict_apply (hMA.preimage hf)] at H
  have hcI:Integrable c μ:=Integrable.of_bound hc.stronglyMeasurable.aestronglyMeasurable 1 (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (hcb a).1];exact (hcb a).2)
  have H' := congrArg ENNReal.ofReal H
  rw [ENNReal.ofReal_toReal (measure_ne_top μ _),ofReal_integral_eq_lintegral_ofReal hcI.integrableOn (Eventually.of_forall fun a=>(hcb a).1)] at H'
  change Measure.map f (μ.restrict B) A=Measure.map f (μ.withDensity (fun a=>ENNReal.ofReal (c a))) A
  rw [Measure.map_apply hf hMA,Measure.restrict_apply (hMA.preimage hf),Measure.map_apply hf hMA,withDensity_apply _ (hMA.preimage hf)]
  exact H'
#print axioms lineCylinderFiniteMeasureExt
#print axioms actualAmbientMarkov_measure
end
end ASEP1D
