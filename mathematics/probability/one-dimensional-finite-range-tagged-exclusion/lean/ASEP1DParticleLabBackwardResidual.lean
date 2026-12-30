import ASEP1DParticleLabWeightedFubini
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def particleLabBackwardResidual (S:Finset ℤ) (F D:(ℤ→Bool)→ℝ) (s t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  F (actualLabOccupation S a s)-F (actualLabOccupation S a t)-
    ∫u in (s:ℝ)..(t:ℝ),D (actualLabOccupation S a u.toNNReal)

theorem particleLabBackwardResidual_integrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (F D:(ℤ→Bool)→ℝ) (hF:Measurable F) (hD:Measurable D) (C K:ℝ) (hC:∀η,|F η|≤C) (hK:∀η,|D η|≤K)
    (s t:NNReal) (hst:s≤t):
    Integrable (particleLabBackwardResidual S F D s t) (pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hI(v:NNReal):Integrable (fun a=>F (actualLabOccupation S a v)) μ:=Integrable.of_bound (hF.comp (labOccupation_measurable S v)).stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hC _)
  have hJ:=particleLabTimeIntegral_integrable S ρ hρ hρ1 p hp s t hst D hD K hK
  exact ((hI s).sub (hI t)).sub hJ

theorem particleLabBackwardResidual_weight (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (F D:(ℤ→Bool)→ℝ) (hF:Measurable F) (hD:Measurable D) (C K:ℝ) (hC:∀η,|F η|≤C) (hK:∀η,|D η|≤K)
    (s t:NNReal) (hst:s≤t) (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ) (hg:Measurable g) (B:ℝ) (hB:0≤B) (hgB:∀a,|g a|≤B):
    (∫a,g a*particleLabBackwardResidual S F D s t a ∂pathLaw S ρ hρ hρ1 p hp)=
      particleLabWeightedMean S ρ hρ hρ1 p hp g F s-particleLabWeightedMean S ρ hρ hρ1 p hp g F t-
        ∫u in (s:ℝ)..(t:ℝ),particleLabWeightedMean S ρ hρ hρ1 p hp g D u.toNNReal:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hgb:∀ᵐa∂μ,‖g a‖≤B:=Eventually.of_forall fun a=>by simpa only [Real.norm_eq_abs] using hgB a
  have hI(v:NNReal):Integrable (fun a=>F (actualLabOccupation S a v)) μ:=Integrable.of_bound (hF.comp (labOccupation_measurable S v)).stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hC _)
  have hGs(v:NNReal):Integrable (fun a=>g a*F (actualLabOccupation S a v)) μ:=(hI v).bdd_mul' hg.stronglyMeasurable.aestronglyMeasurable hgb
  have hJ:=particleLabTimeIntegral_integrable S ρ hρ hρ1 p hp s t hst D hD K hK
  have hGJ:Integrable (fun a=>g a*(∫u in (s:ℝ)..(t:ℝ),D (actualLabOccupation S a u.toNNReal))) μ:=hJ.bdd_mul' hg.stronglyMeasurable.aestronglyMeasurable hgb
  unfold particleLabBackwardResidual
  simp_rw [mul_sub]
  change (∫a,((fun a=>g a*F (actualLabOccupation S a s))-(fun a=>g a*F (actualLabOccupation S a t))) a-g a*(∫u in (s:ℝ)..(t:ℝ),D (actualLabOccupation S a u.toNNReal)) ∂μ)=_
  rw [integral_sub ((hGs s).sub (hGs t)) hGJ]
  simp only [Pi.sub_apply]
  rw [integral_sub (hGs s) (hGs t)]
  rw [particleLabWeightedMean_fubini S ρ hρ hρ1 p hp s t hst D hD K hK g hg B hB hgB]
  rfl
#print axioms particleLabBackwardResidual_integrable
#print axioms particleLabBackwardResidual_weight
end
end ASEP1D
