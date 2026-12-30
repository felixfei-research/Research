import ASEP1DLabPairCylinderExt
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem labMixture_shortPairLaw (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (t:NNReal) (hshort:ambientTaylorRate S p L*(t:ℝ)≤1/2):
    Measure.map (fun a:LabTrajectory=>(a 0,a t)) (labMixtureLaw S ρ hρ hρ1 p hp)=
      Measure.map (fun a:LabTrajectory=>(a t,a 0)) (labMixtureLaw S ρ hρ hρ1 (reversedLineRate p) (fun z=>hp (-z))):=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  let ν:=labMixtureLaw S ρ hρ hρ1 (reversedLineRate p) (fun z=>hp (-z))
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure ν:=labMixtureLaw_probability S ρ hρ hρ1 _ _
  let f:=fun a:LabTrajectory=>(a 0,a t)
  let g:=fun a:LabTrajectory=>(a t,a 0)
  have hf:Measurable f:=(measurable_pi_apply 0).prodMk (measurable_pi_apply t)
  have hg:Measurable g:=(measurable_pi_apply t).prodMk (measurable_pi_apply 0)
  haveI:IsFiniteMeasure (Measure.map f μ):=Measure.isFiniteMeasure_map _ _
  haveI:IsFiniteMeasure (Measure.map g ν):=Measure.isFiniteMeasure_map _ _
  apply lineProductCylinderExt
  intro A B hA hB
  have hmA:=lineCylinderSet_measurable A hA
  have hmB:=lineCylinderSet_measurable B hB
  obtain ⟨U,hU⟩:=hA
  obtain ⟨V,hV⟩:=hB
  obtain ⟨m,hm⟩:=labCylinderSupport_physical U A hU
  obtain ⟨k,hk⟩:=labCylinderSupport_physical V B hV
  let F:=A.indicator (fun _=>(1:ℝ))
  let G:=B.indicator (fun _=>(1:ℝ))
  have hFC:∀η,|F η|≤1:=by intro η;unfold F;by_cases h:η∈A<;>simp [h]
  have hGC:∀η,|G η|≤1:=by intro η;unfold G;by_cases h:η∈B<;>simp [h]
  have H:=labMixture_shortPairAdjoint S hS hSym ρ hρ hρ1 p hp hpos L hL hZ t hshort m k F G (hm L hL) (hk L hL) (measurable_const.indicator hmA) (measurable_const.indicator hmB) 1 1 hFC hGC
  have he1:(fun a:LabTrajectory=>F (a 0)*G (a t))=(f ⁻¹' (A×ˢ B)).indicator (fun _=>(1:ℝ)):=by
    funext a;unfold F G f;by_cases h:a 0∈A<;>by_cases H:a t∈B<;>simp [h,H]
  have he2:(fun a:LabTrajectory=>G (a 0)*F (a t))=(g ⁻¹' (A×ˢ B)).indicator (fun _=>(1:ℝ)):=by
    funext a;unfold F G g;by_cases h:a t∈A<;>by_cases H:a 0∈B<;>simp [h,H]
  rw [he1,he2,integral_indicator (hf (hmA.prod hmB)),integral_indicator (hg (hmA.prod hmB)),integral_const,integral_const] at H
  simp only [smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at H
  change (μ (f ⁻¹' (A×ˢ B))).toReal=(ν (g ⁻¹' (A×ˢ B))).toReal at H
  have H':=congrArg ENNReal.ofReal H
  rw [ENNReal.ofReal_toReal (measure_ne_top μ _),ENNReal.ofReal_toReal (measure_ne_top ν _)] at H'
  change Measure.map f μ (A×ˢ B)=Measure.map g ν (A×ˢ B)
  rw [Measure.map_apply hf (hmA.prod hmB),Measure.map_apply hg (hmA.prod hmB)]
  exact H'
#print axioms labMixture_shortPairLaw
end
end ASEP1D
