import ASEP1DActualAmbientStationaryPair
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem actualAmbientStationaryPair_restrict (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s r t:NNReal) (A:Set (ℤ→Bool)) (hA:MeasurableSet A):
    Measure.map (actualAmbientOrderEnvAdapted S (s+t)) ((pathLaw S ρ hρ hρ1 p hp).restrict (actualAmbientOrderEnvAdapted S s ⁻¹' A))=
      Measure.map (actualAmbientOrderEnvAdapted S (r+t)) ((pathLaw S ρ hρ hρ1 p hp).restrict (actualAmbientOrderEnvAdapted S r ⁻¹' A)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let f:=actualAmbientOrderEnvAdapted S
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hf(v:NNReal):Measurable (f v):=(actualAmbientOrderEnvAdapted_measurable S v).mono (asepFiniteRangeMarkedNaturalPastLE _ v) le_rfl
  haveI:IsFiniteMeasure (Measure.map (f (s+t)) (μ.restrict (f s ⁻¹' A))):=Measure.isFiniteMeasure_map _ _
  apply lineCylinderFiniteMeasureExt
  intro B hB
  have hMB:=lineCylinderSet_measurable B hB
  obtain ⟨V,hV⟩:=hB
  obtain ⟨m,hm⟩:=lineCylinderSupport_physical V B hV
  let G:=A.indicator (fun _=>(1:ℝ))
  let F:=B.indicator (fun _=>(1:ℝ))
  have hG:∀η,|G η|≤1:=by intro η;unfold G;by_cases h:η∈A<;>simp [h]
  have hF:∀η,|F η|≤1:=by intro η;unfold F;by_cases h:η∈B<;>simp [h]
  have H:=actualAmbientStationaryPair_cylinder S hS ρ hρ hρ1 p hp hpos L hL hZ s r t G (measurable_const.indicator hA) 1 (by norm_num) hG m F (hm L hL) (measurable_const.indicator hMB) 1 hF
  have hE(v:NNReal):(fun a=>G (f v a)*F (f (v+t) a))=((f (v+t) ⁻¹' B)∩(f v ⁻¹' A)).indicator (fun _=>(1:ℝ)):=by
    ext a;unfold G F;by_cases h1:f v a∈A<;>by_cases h2:f (v+t) a∈B<;>simp [h1,h2]
  change (∫a,G (f s a)*F (f (s+t) a) ∂μ)=∫a,G (f r a)*F (f (r+t) a) ∂μ at H
  rw [hE s,hE r,integral_indicator ((hMB.preimage (hf _)).inter (hA.preimage (hf _))),integral_indicator ((hMB.preimage (hf _)).inter (hA.preimage (hf _))),integral_const,integral_const] at H
  simp only [smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at H
  have H':=congrArg ENNReal.ofReal H
  rw [ENNReal.ofReal_toReal (measure_ne_top μ _),ENNReal.ofReal_toReal (measure_ne_top μ _)] at H'
  change Measure.map (f (s+t)) (μ.restrict (f s ⁻¹' A)) B=Measure.map (f (r+t)) (μ.restrict (f r ⁻¹' A)) B
  rw [Measure.map_apply (hf _) hMB,Measure.map_apply (hf _) hMB,Measure.restrict_apply (hMB.preimage (hf _)),Measure.restrict_apply (hMB.preimage (hf _))]
  exact H'
theorem actualAmbientStationaryPair_law (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (s r t:NNReal):
    Measure.map (fun a=>(actualAmbientOrderEnvAdapted S s a,actualAmbientOrderEnvAdapted S (s+t) a)) (pathLaw S ρ hρ hρ1 p hp)=
      Measure.map (fun a=>(actualAmbientOrderEnvAdapted S r a,actualAmbientOrderEnvAdapted S (r+t) a)) (pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let f:=actualAmbientOrderEnvAdapted S
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hf(v:NNReal):Measurable (f v):=(actualAmbientOrderEnvAdapted_measurable S v).mono (asepFiniteRangeMarkedNaturalPastLE _ v) le_rfl
  have hpair(v:NNReal):Measurable (fun a=>(f v a,f (v+t) a)):=(hf v).prodMk (hf (v+t))
  haveI:IsFiniteMeasure (Measure.map (fun a=>(f s a,f (s+t) a)) μ):=Measure.isFiniteMeasure_map _ _
  apply Measure.ext_prod
  intro A B hA hB
  have H:=congrArg (fun ν:Measure (ℤ→Bool)=>ν B) (actualAmbientStationaryPair_restrict S hS ρ hρ hρ1 p hp hpos L hL hZ s r t A hA)
  change Measure.map (f (s+t)) (μ.restrict (f s ⁻¹' A)) B=Measure.map (f (r+t)) (μ.restrict (f r ⁻¹' A)) B at H
  rw [Measure.map_apply (hf _) hB,Measure.map_apply (hf _) hB,Measure.restrict_apply (hB.preimage (hf _)),Measure.restrict_apply (hB.preimage (hf _))] at H
  change (Measure.map (fun a=>(f s a,f (s+t) a)) μ) (A×ˢ B)=(Measure.map (fun a=>(f r a,f (r+t) a)) μ) (A×ˢ B)
  rw [Measure.map_apply (hpair _) (hA.prod hB),Measure.map_apply (hpair _) (hA.prod hB)]
  have he(v:NNReal):(fun a=>(f v a,f (v+t) a)) ⁻¹' (A×ˢ B)=(f (v+t) ⁻¹' B)∩(f v ⁻¹' A):=by ext a;simp [and_comm]
  rw [he s,he r]
  exact H
#print axioms actualAmbientStationaryPair_restrict
#print axioms actualAmbientStationaryPair_law
end
end ASEP1D
