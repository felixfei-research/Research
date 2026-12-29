import ASEPActualPalmCloudGraphEndpointVersion
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def actualPalmCloudUnitEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2) (j:ℕ) (a:ActualPalmMarkedRealTimePath):ℝ:=
  ∫v in Ioc (j:ℝ) ((j:ℝ)+1),(actualPalmCloudEnvObs ρ hρ hρ1 f a v.toNNReal)^2

theorem actualPalmCloudEnvSquareProductIntegrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (j:ℕ):
    Integrable (fun z:ActualPalmMarkedRealTimePath×ℝ=>(actualPalmCloudEnvObs ρ hρ hρ1 f z.1 z.2.toNNReal)^2)
      ((actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp).prod (volume.restrict (Ioc (j:ℝ) ((j:ℝ)+1)))):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let X:=fun z:ActualPalmMarkedRealTimePath×ℝ=>actualPalmCloudEnvObs ρ hρ hρ1 f z.1 z.2.toNNReal
  have hX:Measurable X:=actualPalmCloudEnvObsJointMeasurable ρ hρ hρ1 f
  apply (integrable_prod_iff' (hX.pow_const 2).stronglyMeasurable.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun v=>(memLp_two_iff_integrable_sq (actualPalmCloudEnvObsMemLp ρ hρ hρ1 p hp hpos f v.toNNReal).aestronglyMeasurable).mp
    (actualPalmCloudEnvObsMemLp ρ hρ hρ1 p hp hpos f v.toNNReal),?_⟩
  have hm:Measurable (fun v:ℝ=>∫a,‖(X (a,v))^2‖ ∂μ):=by
    have hY:Measurable (fun z:ℝ×ActualPalmMarkedRealTimePath=>‖(X (z.2,z.1))^2‖):=((hX.pow_const 2).norm.comp measurable_swap)
    exact (StronglyMeasurable.integral_prod_right hY.stronglyMeasurable).measurable
  apply Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable (‖f‖^2)
  exact Eventually.of_forall fun v=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _=>norm_nonneg _)]
    have he:∀a:ActualPalmMarkedRealTimePath,‖(X (a,v))^2‖=(X (a,v))^2:=fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simp_rw [he]
    change (∫a,(actualPalmCloudEnvObs ρ hρ hρ1 f a v.toNNReal)^2 ∂μ)≤_
    rw [actualPalmCloudEnvObsSquareMean ρ hρ hρ1 p hp hpos]
    exact pow_le_pow_left₀ (norm_nonneg _) (actualPalmCloudBernoulliRealLpNormLE ρ hρ hρ1 f) 2

theorem actualPalmCloudUnitEnergyMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (j:ℕ):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    Integrable (actualPalmCloudUnitEnergy ρ hρ hρ1 f j) μ∧
      (∫a,actualPalmCloudUnitEnergy ρ hρ hρ1 f j a ∂μ)≤‖f‖^2:=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  have H:=actualPalmCloudEnvSquareProductIntegrable ρ hρ hρ1 p hp hpos f j
  refine ⟨H.integral_prod_left,?_⟩
  unfold actualPalmCloudUnitEnergy
  rw [integral_integral_swap H]
  simp_rw [actualPalmCloudEnvObsSquareMean ρ hρ hρ1 p hp hpos]
  rw [integral_const,measureReal_restrict_apply_univ,Measure.real,Real.volume_Ioc,add_sub_cancel_left,ENNReal.ofReal_one,ENNReal.toReal_one,one_smul]
  exact pow_le_pow_left₀ (norm_nonneg _) (actualPalmCloudBernoulliRealLpNormLE ρ hρ hρ1 f) 2

#print axioms actualPalmCloudUnitEnergy
#print axioms actualPalmCloudEnvSquareProductIntegrable
#print axioms actualPalmCloudUnitEnergyMean
end
end ASEPTwoPin
