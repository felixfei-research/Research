import ASEP1DReadyStationaryEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem ambient_initialStratumEnergy (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (Q:ℕ) (d:LineL2 ρ hρ hρ1) (A B C:ℝ)
    (hA: (∫η in anchorVacancySet (Q:ℤ),(d η)^2 ∂palmMeasure ρ hρ hρ1)≤A)
    (hBC:∀t:NNReal,(lineEndpointNorm false S hS ρ hρ hρ1 p hp hpos d t)^2≤ B*(t:ℝ)+C*(t:ℝ)^2)
    (E:Set (ℤ→Bool)) (hE:MeasurableSet E) (M:ℕ) (v:ℕ→NNReal)
    (hReady:∀F:Set (ℤ→Bool),MeasurableSet F→
      (1/8:ℝ)*(pathLaw S ρ hρ hρ1 p hp).real ((actualAmbientOrderEnvAdapted S 0)⁻¹'(E∩F))≤
      ∑k∈Finset.range (M+1),∫ω in (actualAmbientOrderEnvAdapted S 0)⁻¹'(E∩F),
        anchorReadyIndicator Q (actualAmbientOrderEnvAdapted S (v k) ω) ∂pathLaw S ρ hρ hρ1 p hp):
    (∫η in E,(d η)^2∂palmMeasure ρ hρ hρ1)≤8*∑k∈Finset.range (M+1),(2*A+2*(B*(v k:ℝ)+C*(v k:ℝ)^2)):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let f:=actualAmbientOrderEnvAdapted S 0
  let R:=fun k=>(actualAmbientOrderEnvAdapted S (v k))⁻¹'(anchorReadySet Q)
  have hf:Measurable f:=(actualAmbientOrderEnvAdapted_measurable S 0).mono (asepFiniteRangeMarkedNaturalPastLE _ 0) le_rfl
  have hR:∀k,MeasurableSet (R k):=fun k=>((actualAmbientOrderEnvAdapted_measurable S (v k)).mono (asepFiniteRangeMarkedNaturalPastLE _ _) le_rfl) (anchorReadySet_measurable Q)
  have hBound:∀F:Set (ℤ→Bool),MeasurableSet F→ μ.real (f⁻¹'(E∩F))≤8*∑k∈Finset.range (M+1),μ.real (f⁻¹'(E∩F)∩R k):=by
    intro F hF
    have H:=hReady F hF
    have e:∀k,(∫ω in f⁻¹'(E∩F),anchorReadyIndicator Q (actualAmbientOrderEnvAdapted S (v k) ω)∂μ)=μ.real (f⁻¹'(E∩F)∩R k):=by
      intro k
      change (∫ω in f⁻¹'(E∩F),(R k).indicator (fun _=>(1:ℝ)) ω ∂μ)=_
      rw [integral_indicator (hR k),Measure.restrict_restrict (hR k),integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Set.inter_comm];rfl
    change (1/8:ℝ)*μ.real (f⁻¹'(E∩F))≤∑k∈Finset.range (M+1),∫ω in f⁻¹'(E∩F),anchorReadyIndicator Q (actualAmbientOrderEnvAdapted S (v k) ω)∂μ at H
    simp_rw [e] at H
    linarith
  have hg:Measurable (fun η=>(d η)^2):=(Lp.stronglyMeasurable d).measurable.pow_const _
  have hI:Integrable (fun η=>(d η)^2) (Measure.map f μ):=by
    rw [actualAmbientOrderEnv_stationary S hS ρ hρ hρ1 p hp hpos 0]
    exact (memLp_two_iff_integrable_sq (Lp.memLp d).aestronglyMeasurable).mp (Lp.memLp d)
  have H:=readyMeasure_weightIntegral μ f hf E hE M R hR 8 (by norm_num) hBound (fun η=>(d η)^2) hg (fun η=>sq_nonneg _) hI
  rw [ambient_setIntegral_stationary S hS ρ hρ hρ1 p hp hpos 0 E hE _ hg] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro k hk
  exact ambient_readyEnergy S hS ρ hρ hρ1 p hp hpos Q d A B C hA hBC (v k)
#print axioms ambient_initialStratumEnergy
end
end ASEP1D
