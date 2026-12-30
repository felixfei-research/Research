import ASEP1DLabTrajectoryIntegralActual
import ASEP1DGenericTwoSidedResidual
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labMixture_integral_expand (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (g:LabTrajectory→ℝ) (hg:Measurable g) (K:ℝ) (hgK:∀a,|g a|≤K):
    (∫a,g a∂labMixtureLaw S ρ hρ hρ1 p hp)=ρ*(∫a,g (labTrajectory S a)∂pathLaw S ρ hρ hρ1 p hp)+
      (1-ρ)*(∫a,g (holeLabTrajectory S a)∂pathLaw S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z))) :=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  haveI:IsProbabilityMeasure (pathLaw S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z))):=asepFiniteRangeMarkedRealTimeProbability _ _ _ _ _ _
  let μ:=Measure.map (labTrajectory S) (pathLaw S ρ hρ hρ1 p hp)
  let ν:=Measure.map (holeLabTrajectory S) (pathLaw S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z)))
  haveI:IsProbabilityMeasure μ:=Measure.isProbabilityMeasure_map (labTrajectory_measurable S).aemeasurable
  haveI:IsProbabilityMeasure ν:=Measure.isProbabilityMeasure_map (holeLabTrajectory_measurable S).aemeasurable
  have hI:Integrable g μ:=Integrable.of_bound hg.stronglyMeasurable.aestronglyMeasurable K (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hgK a)
  have hJ:Integrable g ν:=Integrable.of_bound hg.stronglyMeasurable.aestronglyMeasurable K (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hgK a)
  unfold labMixtureLaw
  change (∫a,g a∂(ENNReal.ofReal ρ • μ+ENNReal.ofReal (1-ρ) • ν))=_
  rw [integral_add_measure (hI.smul_measure (by simp)) (hJ.smul_measure (by simp)),integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal hρ.le,ENNReal.toReal_ofReal (by linarith:0≤1-ρ)]
  unfold μ ν
  rw [integral_map (labTrajectory_measurable S).aemeasurable hg.aestronglyMeasurable,integral_map (holeLabTrajectory_measurable S).aemeasurable hg.aestronglyMeasurable]
  rfl
theorem labMixture_weightedTrajectoryIntegral (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (hst:s≤t) (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (g:LabTrajectory→ℝ) (hg:Measurable g) (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K):
    (∫a,g a*labTrajectoryIntegral s t F a ∂labMixtureLaw S ρ hρ hρ1 p hp)=
      ∫v in (s:ℝ)..(t:ℝ),labMixtureWeightedMean S ρ hρ hρ1 p hp g F v.toNNReal:=by
  let H:=fun a=>g a*labTrajectoryIntegral s t F a
  have hH:Measurable H:=hg.mul ((labTrajectoryIntegral_past s t hst F hM).mono (labPast_le t) le_rfl)
  have hB:∀a,|H a|≤K*(C*((t:ℝ)-(s:ℝ))):=fun a=>by
    unfold H;rw [abs_mul];exact mul_le_mul (hgK _) (labTrajectoryIntegral_bound s t hst F C hC _) (abs_nonneg _) hK
  have hr:0<1-ρ:=by linarith
  have hr1:1-ρ<1:=by linarith
  let q:=reversedLineRate p
  have hq:∀z,0≤q z:=fun z=>hp (-z)
  let gp:=g∘labTrajectory S
  let gh:=g∘holeLabTrajectory S
  let E:=F∘labComplement
  let m:=particleLabWeightedMean S ρ hρ hρ1 p hp gp F
  let n:=particleLabWeightedMean S (1-ρ) hr hr1 q hq gh E
  have hgp:Measurable gp:=hg.comp (labTrajectory_measurable S)
  have hgh:Measurable gh:=hg.comp (holeLabTrajectory_measurable S)
  have H1:(∫a,H (labTrajectory S a)∂pathLaw S ρ hρ hρ1 p hp)=∫v in (s:ℝ)..(t:ℝ),m v.toNNReal:=by
    rw [←particleLabWeightedMean_fubini S ρ hρ hρ1 p hp s t hst F hM C hC gp hgp K hK (fun a=>hgK _)]
    apply integral_congr_ae
    filter_upwards [labTrajectoryIntegral_particleAE S hS ρ hρ hρ1 p hp s t hst R F hF hM C hC] with a ha
    change g (labTrajectory S a)*labTrajectoryIntegral s t F (labTrajectory S a)=g (labTrajectory S a)*(∫v in (s:ℝ)..(t:ℝ),F (actualLabOccupation S a v.toNNReal))
    rw [ha]
  have H2:(∫a,H (holeLabTrajectory S a)∂pathLaw S (1-ρ) hr hr1 q hq)=∫v in (s:ℝ)..(t:ℝ),n v.toNNReal:=by
    rw [←particleLabWeightedMean_fubini S (1-ρ) hr hr1 q hq s t hst E (hM.comp labComplement_measurable) C (fun η=>hC _) gh hgh K hK (fun a=>hgK _)]
    apply integral_congr_ae
    filter_upwards [labTrajectoryIntegral_holeAE S hS (1-ρ) hr hr1 q hq s t hst R F hF hM C hC] with a ha
    change g (holeLabTrajectory S a)*labTrajectoryIntegral s t F (holeLabTrajectory S a)=g (holeLabTrajectory S a)*(∫v in (s:ℝ)..(t:ℝ),F (labComplement (actualLabOccupation S a v.toNNReal)))
    rw [ha]
  have hm:IntervalIntegrable (fun v:ℝ=>m v.toNNReal) volume (s:ℝ) (t:ℝ):=
    boundedTime_intervalIntegrable m (particleLabWeightedMean_measurable S ρ hρ hρ1 p hp gp hgp F hM) (K*C) (particleLabWeightedMean_bound S ρ hρ hρ1 p hp gp K hK (fun a=>hgK _) F C hC) _ _
  have hn:IntervalIntegrable (fun v:ℝ=>n v.toNNReal) volume (s:ℝ) (t:ℝ):=
    boundedTime_intervalIntegrable n (particleLabWeightedMean_measurable S _ _ _ _ _ gh hgh E (hM.comp labComplement_measurable)) (K*C) (particleLabWeightedMean_bound S _ _ _ _ _ gh K hK (fun a=>hgK _) E C (fun η=>hC _)) _ _
  change (∫a,H a∂labMixtureLaw S ρ hρ hρ1 p hp)=_
  rw [labMixture_integral_expand S ρ hρ hρ1 p hp H hH _ hB,H1,H2]
  have he:(fun v:ℝ=>labMixtureWeightedMean S ρ hρ hρ1 p hp g F v.toNNReal)=(fun v:ℝ=>ρ*m v.toNNReal+(1-ρ)*n v.toNNReal):=funext fun v=>labMixtureWeightedMean_expand S ρ hρ hρ1 p hp g hg K hK hgK F hM C hC v.toNNReal
  rw [he,intervalIntegral.integral_add (hm.const_mul _) (hn.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
#print axioms labMixture_integral_expand
#print axioms labMixture_weightedTrajectoryIntegral
end
end ASEP1D
