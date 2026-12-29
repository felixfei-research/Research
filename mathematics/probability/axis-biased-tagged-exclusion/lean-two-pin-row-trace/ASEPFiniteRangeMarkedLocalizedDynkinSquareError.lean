import ASEPFiniteRangeMarkedBracketIntegratedIdentity
import ASEPActualPalmMarkedLocalizedDynkinSquareError
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedLocalizedDynkinSquareError (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ)
    (s d:NNReal) (B:Set (ASEPFiniteRangeMarkedRealTimePath D)) (ε:ℝ) (hε:0<ε):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
    let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
    let X:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re
    |(∫a in B,(asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a)^2 ∂μ)-(∫a in B,(X a)^2 ∂μ)|≤
      ε*(∫a,(X a)^2 ∂μ)+(1+ε⁻¹)*(d:ℝ)^2*‖G‖^2:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  let X:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re
  let I:=asepFiniteRangeMarkedSupIntegrated D G s d
  let M:=asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d
  have hXlp:MemLp X 2 μ:=(asepFiniteRangeMarkedCylinderEndpointL2 D μ F (s+d)).sub (asepFiniteRangeMarkedCylinderEndpointL2 D μ F s)
  have hMlp:MemLp M 2 μ:=hXlp.sub (asepFiniteRangeMarkedSupIntegratedL2 D μ G s d)
  have hX:Integrable (fun a=>X a^2) μ:=(memLp_two_iff_integrable_sq hXlp.aestronglyMeasurable).mp hXlp
  have hM:Integrable (fun a=>M a^2) μ:=(memLp_two_iff_integrable_sq hMlp.aestronglyMeasurable).mp hMlp
  have hP (a:(ASEPFiniteRangeMarkedRealTimePath D)):|M a^2-X a^2|≤ε*X a^2+(1+ε⁻¹)*(d:ℝ)^2*‖G‖^2:=by
    change |(X a-I a)^2-X a^2|≤_
    have hI:=asepFiniteRangeMarkedSupIntegratedBound D G s d a
    have hG:0≤(d:ℝ)*‖G‖:=mul_nonneg d.2 (norm_nonneg _)
    have hI2:I a^2≤(d:ℝ)^2*‖G‖^2:=by
      nlinarith [mul_nonneg (sub_nonneg.mpr hI) (add_nonneg hG (abs_nonneg (I a))),sq_abs (I a)]
    exact (actualPalmSquarePerturbationBound (X a) (I a) ε hε).trans (by
      have H:=mul_le_mul_of_nonneg_left hI2 (by positivity:0≤1+ε⁻¹)
      nlinarith)
  change |(∫a in B,M a^2 ∂μ)-(∫a in B,X a^2 ∂μ)|≤_
  rw [←integral_sub hM.integrableOn hX.integrableOn,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hQ:Integrable (fun a=>ε*X a^2+(1+ε⁻¹)*(d:ℝ)^2*‖G‖^2) μ:=(hX.const_mul ε).add (integrable_const _)
  calc
    _≤∫a in B,ε*X a^2+(1+ε⁻¹)*(d:ℝ)^2*‖G‖^2 ∂μ:=integral_mono_ae (hM.sub hX).integrableOn.norm hQ.integrableOn (Eventually.of_forall fun a=>by change ‖M a^2-X a^2‖≤_;rw [Real.norm_eq_abs];exact hP a)
    _≤∫a,ε*X a^2+(1+ε⁻¹)*(d:ℝ)^2*‖G‖^2 ∂μ:=setIntegral_le_integral hQ (Eventually.of_forall fun _=>by positivity)
    _=_:=by rw [integral_add (hX.const_mul ε) (integrable_const _),integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]

#print axioms asepFiniteRangeMarkedLocalizedDynkinSquareError
end
end ASEPTwoPin
