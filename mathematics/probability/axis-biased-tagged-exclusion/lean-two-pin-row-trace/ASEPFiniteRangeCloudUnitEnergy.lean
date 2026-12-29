import ASEPFiniteRangeCloudGraphEndpointVersion
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeCloudUnitEnergy (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2) (j:ℕ) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  ∫v in Ioc (j:ℝ) ((j:ℝ)+1),(asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a v.toNNReal)^2

theorem asepFiniteRangeCloudEnvSquareProductIntegrable (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f:GlobalCloudL2) (j:ℕ):
    Integrable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>(asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f z.1 z.2.toNNReal)^2)
      ((asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp).prod (volume.restrict (Ioc (j:ℝ) ((j:ℝ)+1)))):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let X:=fun z:(ASEPFiniteRangeMarkedRealTimePath D)×ℝ=>asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f z.1 z.2.toNNReal
  have hX:Measurable X:=asepFiniteRangeCloudEnvObsJointMeasurable D ρ hρ hρ1 f
  apply (integrable_prod_iff' (hX.pow_const 2).stronglyMeasurable.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun v=>(memLp_two_iff_integrable_sq (asepFiniteRangeCloudEnvObsMemLp D hD ρ hρ hρ1 p hp hpos f v.toNNReal).aestronglyMeasurable).mp
    (asepFiniteRangeCloudEnvObsMemLp D hD ρ hρ hρ1 p hp hpos f v.toNNReal),?_⟩
  have hm:Measurable (fun v:ℝ=>∫a,‖(X (a,v))^2‖ ∂μ):=by
    have hY:Measurable (fun z:ℝ×(ASEPFiniteRangeMarkedRealTimePath D)=>‖(X (z.2,z.1))^2‖):=((hX.pow_const 2).norm.comp measurable_swap)
    exact (StronglyMeasurable.integral_prod_right hY.stronglyMeasurable).measurable
  apply Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable (‖f‖^2)
  exact Eventually.of_forall fun v=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _=>norm_nonneg _)]
    have he:∀a:(ASEPFiniteRangeMarkedRealTimePath D),‖(X (a,v))^2‖=(X (a,v))^2:=fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simp_rw [he]
    change (∫a,(asepFiniteRangeCloudEnvObs D ρ hρ hρ1 f a v.toNNReal)^2 ∂μ)≤_
    rw [asepFiniteRangeCloudEnvObsSquareMean D hD ρ hρ hρ1 p hp hpos]
    exact pow_le_pow_left₀ (norm_nonneg _) (actualPalmCloudBernoulliRealLpNormLE ρ hρ hρ1 f) 2

theorem asepFiniteRangeCloudUnitEnergyMean (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f:GlobalCloudL2) (j:ℕ):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    Integrable (asepFiniteRangeCloudUnitEnergy D ρ hρ hρ1 f j) μ∧
      (∫a,asepFiniteRangeCloudUnitEnergy D ρ hρ hρ1 f j a ∂μ)≤‖f‖^2:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  have H:=asepFiniteRangeCloudEnvSquareProductIntegrable D hD ρ hρ hρ1 p hp hpos f j
  refine ⟨H.integral_prod_left,?_⟩
  unfold asepFiniteRangeCloudUnitEnergy
  rw [integral_integral_swap H]
  simp_rw [asepFiniteRangeCloudEnvObsSquareMean D hD ρ hρ hρ1 p hp hpos]
  rw [integral_const,measureReal_restrict_apply_univ,Measure.real,Real.volume_Ioc,add_sub_cancel_left,ENNReal.ofReal_one,ENNReal.toReal_one,one_smul]
  exact pow_le_pow_left₀ (norm_nonneg _) (actualPalmCloudBernoulliRealLpNormLE ρ hρ hρ1 f) 2

#print axioms asepFiniteRangeCloudUnitEnergy
#print axioms asepFiniteRangeCloudEnvSquareProductIntegrable
#print axioms asepFiniteRangeCloudUnitEnergyMean
end
end ASEPTwoPin
