import ASEP1DLabNaturalPast
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def labMixtureWeightedMean (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (g:LabTrajectory→ℝ) (F:(ℤ→Bool)→ℝ) (t:NNReal):ℝ:=
  ∫a,g a*F (a t) ∂labMixtureLaw S ρ hρ hρ1 p hp
theorem labMixtureWeightedMean_expand (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (g:LabTrajectory→ℝ) (hg:Measurable g) (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K)
    (F:(ℤ→Bool)→ℝ) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C) (t:NNReal):
    labMixtureWeightedMean S ρ hρ hρ1 p hp g F t=ρ*particleLabWeightedMean S ρ hρ hρ1 p hp (g∘labTrajectory S) F t+
      (1-ρ)*particleLabWeightedMean S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z)) (g∘holeLabTrajectory S) (F∘labComplement) t:=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  haveI:IsProbabilityMeasure (pathLaw S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z))):=asepFiniteRangeMarkedRealTimeProbability _ _ _ _ _ _
  let μ:=Measure.map (labTrajectory S) (pathLaw S ρ hρ hρ1 p hp)
  let ν:=Measure.map (holeLabTrajectory S) (pathLaw S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z)))
  haveI:IsProbabilityMeasure μ:=Measure.isProbabilityMeasure_map (labTrajectory_measurable S).aemeasurable
  haveI:IsProbabilityMeasure ν:=Measure.isProbabilityMeasure_map (holeLabTrajectory_measurable S).aemeasurable
  let H:=fun a:NNReal→ℤ→Bool=>g a*F (a t)
  have hH:Measurable H:=hg.mul (hM.comp (measurable_pi_apply t))
  have hI:Integrable H μ:=Integrable.of_bound hH.stronglyMeasurable.aestronglyMeasurable (K*C) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];change |g a*F (a t)|≤K*C;rw [abs_mul];exact mul_le_mul (hgK _) (hC _) (abs_nonneg _) hK)
  have hJ:Integrable H ν:=Integrable.of_bound hH.stronglyMeasurable.aestronglyMeasurable (K*C) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];change |g a*F (a t)|≤K*C;rw [abs_mul];exact mul_le_mul (hgK _) (hC _) (abs_nonneg _) hK)
  unfold labMixtureWeightedMean labMixtureLaw
  change (∫a,H a ∂(ENNReal.ofReal ρ • μ+ENNReal.ofReal (1-ρ) • ν))=_
  rw [integral_add_measure (hI.smul_measure (by simp)) (hJ.smul_measure (by simp)),integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal hρ.le,ENNReal.toReal_ofReal (by linarith:0≤1-ρ)]
  unfold μ ν
  rw [integral_map (labTrajectory_measurable S).aemeasurable hH.aestronglyMeasurable,integral_map (holeLabTrajectory_measurable S).aemeasurable hH.aestronglyMeasurable]
  rfl
theorem labMixtureWeightedMean_measurable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (g:LabTrajectory→ℝ) (hg:Measurable g) (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K)
    (F:(ℤ→Bool)→ℝ) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    Measurable (labMixtureWeightedMean S ρ hρ hρ1 p hp g F):=by
  have he:labMixtureWeightedMean S ρ hρ hρ1 p hp g F=fun t=>ρ*particleLabWeightedMean S ρ hρ hρ1 p hp (g∘labTrajectory S) F t+
      (1-ρ)*particleLabWeightedMean S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z)) (g∘holeLabTrajectory S) (F∘labComplement) t:=funext (labMixtureWeightedMean_expand S ρ hρ hρ1 p hp g hg K hK hgK F hM C hC)
  rw [he]
  exact ((particleLabWeightedMean_measurable S ρ hρ hρ1 p hp (g∘labTrajectory S) (hg.comp (labTrajectory_measurable S)) F hM).const_mul _).add
    ((particleLabWeightedMean_measurable S (1-ρ) (by linarith) (by linarith) _ _ _ (hg.comp (holeLabTrajectory_measurable S)) _ (hM.comp labComplement_measurable)).const_mul _)
theorem labMixtureWeightedMean_bound (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (g:LabTrajectory→ℝ) (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K)
    (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (t:NNReal):
    |labMixtureWeightedMean S ρ hρ hρ1 p hp g F t|≤K*C:=by
  haveI:=labMixtureLaw_probability S ρ hρ hρ1 p hp
  unfold labMixtureWeightedMean
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ:=labMixtureLaw S ρ hρ hρ1 p hp) (f:=fun a=>g a*F (a t)) (C:=K*C) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul (hgK a) (hC _) (abs_nonneg _) hK)
#print axioms labMixtureWeightedMean_expand
#print axioms labMixtureWeightedMean_measurable
#print axioms labMixtureWeightedMean_bound
end
end ASEP1D
