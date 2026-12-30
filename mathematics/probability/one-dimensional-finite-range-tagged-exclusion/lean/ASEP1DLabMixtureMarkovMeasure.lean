import ASEP1DLabMixtureMarkovCylinder
import ASEP1DActualAmbientMarkovMeasure
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem labMixtureMarkov_measure (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s t:NNReal) (hst:s≤t) (B:Set (LabTrajectory))
    (hB:@MeasurableSet _ (labPast s) B):
    Measure.map ((fun a:LabTrajectory=>a t)) ((labMixtureLaw S ρ hρ hρ1 p hp).restrict B)=
    Measure.map ((fun a:LabTrajectory=>a t)) ((labMixtureLaw S ρ hρ hρ1 p hp).withDensity
      (fun a=>ENNReal.ofReal (@clippedConditional _ MeasurableSpace.pi (labCurrentSigma S s) (labMixtureLaw S ρ hρ hρ1 p hp) B a))):=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  let c:=@clippedConditional _ MeasurableSpace.pi (labCurrentSigma S s) μ B
  let f:=(fun a:LabTrajectory=>a t)
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability S ρ hρ hρ1 p hp
  have hf:Measurable f:=measurable_pi_apply t
  have hc:Measurable c:=(@clippedConditional_measurable _ MeasurableSpace.pi (labCurrentSigma S s) μ B).mono ((labCurrentSigma_lePast S s).trans (labPast_le s)) le_rfl
  have hB0:MeasurableSet B:=labPast_le s B hB
  have hcb:∀a,0≤c a∧c a≤1:=fun a=>@clippedConditional_bounds _ MeasurableSpace.pi (labCurrentSigma S s) μ B a
  haveI:IsFiniteMeasure (Measure.map f (μ.restrict B)):=Measure.isFiniteMeasure_map (μ.restrict B) f
  apply lineCylinderFiniteMeasureExt
  intro A hA
  have hMA:=lineCylinderSet_measurable A hA
  obtain ⟨V,hV⟩:=hA
  obtain ⟨n,hn⟩:=labCylinderSupport_physical V A hV
  let F:=A.indicator (fun _=>(1:ℝ))
  have hF:labPhysicalSupport (ambientRadius L n) F:=hn L hL
  have hMF:Measurable F:=measurable_const.indicator hMA
  have hC:∀η,|F η|≤1:=by intro η;unfold F;by_cases h:η∈A<;>simp [h]
  have H:=labMixtureMarkov_cylinder S hS hSym ρ hρ hρ1 p hp hpos L hL hZ s t hst B hB n F hF hMF 1 hC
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
#print axioms labMixtureMarkov_measure
end
end ASEP1D
