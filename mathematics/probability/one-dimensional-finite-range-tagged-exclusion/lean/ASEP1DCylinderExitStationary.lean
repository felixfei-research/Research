import ASEP1DCylinderExitBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def envCylinderEvent (D:Finset Site) (A:Set ActualPalmConfig) (s:NNReal):Set (ASEPFiniteRangeMarkedRealTimePath D):=
  (fun a=>asepFiniteRangeMarkedEnvRegularization D a s) ⁻¹' A
theorem envCylinderEvent_measurable (D:Finset Site) (A:Set ActualPalmConfig) (hA:MeasurableSet A) (s:NNReal):
    MeasurableSet (envCylinderEvent D A s):=hA.preimage (asepFiniteRangeMarkedEnvRegularizationMeasurable D s)
theorem envCylinderEvent_stationary (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z)
    (A:Set ActualPalmConfig) (hA:MeasurableSet A) (s:NNReal):
    asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp (envCylinderEvent D A s)=actualPalmBernoulliMeasure ρ hρ hρ1 A:=by
  unfold envCylinderEvent
  rw [←Measure.map_apply (asepFiniteRangeMarkedEnvRegularizationMeasurable D s) hA,asepFiniteRangeMarkedEnvRegularizedStationary ρ hρ hρ1 D hD p hp]
theorem envCylinderExit_mass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D V:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z)
    (A:Set ActualPalmConfig) (hA:∀η ξ:ActualPalmConfig,(∀x∈V,η x=ξ x)→(η∈A↔ξ∈A))
    (s t:NNReal) (hst:s<t) (hsmall:(8*(∑z∈D,p z))*((t:ℝ)-(s:ℝ))≤1/2):
    asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp (envCylinderEvent D A s∩(envCylinderEvent D A t)ᶜ)≤
      actualPalmBernoulliMeasure ρ hρ hρ1 A * ENNReal.ofReal (localCylinderExitBound D V p ((t:ℝ)-(s:ℝ))):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let ν:=actualPalmBernoulliMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure (actualPalmBernoulliMeasure ρ hρ hρ1):=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  haveI:IsProbabilityMeasure ν:=inferInstance
  let d:ℝ:=(t:ℝ)-(s:ℝ)
  have hd:0≤d:=sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst.le)
  let K:=asepFiniteRangeEnvironmentKernel D p hp d hd
  have hAm:MeasurableSet A:=actualPalmCylinderSetMeasurable ⟨V,hA⟩
  let f:=fun a:ASEPFiniteRangeMarkedRealTimePath D=>(asepFiniteRangeMarkedEnvRegularization D a s,asepFiniteRangeMarkedEnvRegularization D a t)
  have hf:Measurable f:=(asepFiniteRangeMarkedEnvRegularizationMeasurable D s).prodMk (asepFiniteRangeMarkedEnvRegularizationMeasurable D t)
  have H:=asepFiniteRangeMarkedEnvRegularizedPairLaw ρ hρ hρ1 D hD p hp s t hst
  change μ (f ⁻¹' (A×ˢAᶜ))≤_
  rw [←Measure.map_apply hf (hAm.prod hAm.compl),H,Measure.compProd_apply_prod hAm hAm.compl]
  calc
    _≤∫⁻η in A,ENNReal.ofReal (localCylinderExitBound D V p d) ∂ν:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hAm] with η hη
      exact localCylinderExitBound_kernel D V p hp A hA η hη d hd hsmall
    _=_:=by rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,mul_comm]
theorem stationary_enter_exit_equal {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ] (A B:Set Ω)
    (hA:MeasurableSet A) (hB:MeasurableSet B) (h:μ A=μ B):
    μ (Aᶜ∩B)=μ (A∩Bᶜ):=by
  have h1:μ A=μ (A∩B)+μ (A∩Bᶜ):=by
    rw [←measure_union (by exact disjoint_left.mpr (fun x hx hy=>hy.2 hx.2)) (hA.inter hB.compl)]
    congr 1;ext x;simp only [mem_union,mem_inter_iff,mem_compl_iff];tauto
  have h2:μ B=μ (A∩B)+μ (Aᶜ∩B):=by
    rw [←measure_union (by exact disjoint_left.mpr (fun x hx hy=>hy.1 hx.1)) (hA.compl.inter hB)]
    congr 1;ext x;simp only [mem_union,mem_inter_iff,mem_compl_iff];tauto
  rw [h1,h2] at h
  exact (ENNReal.add_right_inj (measure_ne_top μ _)).mp h.symm
#print axioms envCylinderEvent_measurable
#print axioms envCylinderEvent_stationary
#print axioms envCylinderExit_mass
#print axioms stationary_enter_exit_equal
end
end ASEP1D
