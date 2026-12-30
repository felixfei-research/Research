import ASEP1DParticleLabMeanDynkin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def labMixtureMean (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (F:(ℤ→Bool)→ℝ) (t:NNReal):ℝ:=
  ∫a,F (a t) ∂labMixtureLaw S ρ hρ hρ1 p hp
theorem labMixtureMean_expand (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (F:(ℤ→Bool)→ℝ) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C) (t:NNReal):
    labMixtureMean S ρ hρ hρ1 p hp F t=ρ*particleLabMean S ρ hρ hρ1 p hp F t+
      (1-ρ)*particleLabMean S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z)) (F∘labComplement) t:=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  haveI:IsProbabilityMeasure (pathLaw S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z))):=asepFiniteRangeMarkedRealTimeProbability _ _ _ _ _ _
  let μ:=Measure.map (labTrajectory S) (pathLaw S ρ hρ hρ1 p hp)
  let ν:=Measure.map (holeLabTrajectory S) (pathLaw S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z)))
  haveI:IsProbabilityMeasure μ:=Measure.isProbabilityMeasure_map (labTrajectory_measurable S).aemeasurable
  haveI:IsProbabilityMeasure ν:=Measure.isProbabilityMeasure_map (holeLabTrajectory_measurable S).aemeasurable
  let H:=fun a:NNReal→ℤ→Bool=>F (a t)
  have hH:Measurable H:=hM.comp (measurable_pi_apply t)
  have hI:Integrable H μ:=Integrable.of_bound hH.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hC _)
  have hJ:Integrable H ν:=Integrable.of_bound hH.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hC _)
  unfold labMixtureMean labMixtureLaw
  change (∫a,H a ∂(ENNReal.ofReal ρ • μ+ENNReal.ofReal (1-ρ) • ν))=_
  rw [integral_add_measure (hI.smul_measure (by simp)) (hJ.smul_measure (by simp)),integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal hρ.le,ENNReal.toReal_ofReal (by linarith:0≤1-ρ)]
  unfold μ ν
  rw [integral_map (labTrajectory_measurable S).aemeasurable hH.aestronglyMeasurable,integral_map (holeLabTrajectory_measurable S).aemeasurable hH.aestronglyMeasurable]
  rfl
theorem labMixtureMean_measurable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (F:(ℤ→Bool)→ℝ) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    Measurable (labMixtureMean S ρ hρ hρ1 p hp F):=by
  have he:labMixtureMean S ρ hρ hρ1 p hp F=fun t=>ρ*particleLabMean S ρ hρ hρ1 p hp F t+
      (1-ρ)*particleLabMean S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z)) (F∘labComplement) t:=funext (labMixtureMean_expand S ρ hρ hρ1 p hp F hM C hC)
  rw [he]
  exact ((particleLabMean_measurable S ρ hρ hρ1 p hp F hM).const_mul _).add
    ((particleLabMean_measurable S (1-ρ) (by linarith) (by linarith) _ _ _ (hM.comp labComplement_measurable)).const_mul _)
theorem labMixtureMean_bound (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (t:NNReal):
    |labMixtureMean S ρ hρ hρ1 p hp F t|≤C:=by
  haveI:=labMixtureLaw_probability S ρ hρ hρ1 p hp
  unfold labMixtureMean
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ:=labMixtureLaw S ρ hρ hρ1 p hp) (f:=fun a=>F (a t)) (C:=C) (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hC _)
theorem labMixtureMean_initial (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (F:(ℤ→Bool)→ℝ) (hM:Measurable F):
    labMixtureMean S ρ hρ hρ1 p hp F 0=∫η,F η∂palmMeasure ρ hρ hρ1:=by
  unfold labMixtureMean
  rw [←integral_map (show Measurable (fun ζ:NNReal→ℤ→Bool=>ζ 0) from measurable_pi_apply 0).aemeasurable hM.aestronglyMeasurable,labMixture_initialLaw S hS ρ hρ hρ1 p hp]
#print axioms labMixtureMean_expand
#print axioms labMixtureMean_measurable
#print axioms labMixtureMean_bound
#print axioms labMixtureMean_initial
end
end ASEP1D
