import ASEPFiniteRangeMarkedEnvironmentEndpointEnergy
import ASEPActualPalmMarkedEnvironmentIncrementEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 300000

theorem asepFiniteRangeMarkedEnvDynkinIncrementSquareError (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (s d:NNReal) (ε:ℝ) (hε:0<ε):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
    let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
    let X:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re
    |(∫a,(asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a)^2 ∂μ)-(∫a,(X a)^2 ∂μ)|≤
      ε*(∫a,(X a)^2 ∂μ)+(1+ε⁻¹)*(d:ℝ)^2*‖G‖^2:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  let X:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re
  let I:=asepFiniteRangeMarkedSupIntegrated D G s d
  let M:=asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d
  have hX:Integrable (fun a=>X a^2) μ:=by
    apply Integrable.of_bound (((asepFiniteRangeMarkedRegularizedSupRealIntegrable D μ F (s+d)).sub (asepFiniteRangeMarkedRegularizedSupRealIntegrable D μ F s)).aestronglyMeasurable.pow 2) ((2*‖F‖)^2)
    apply Eventually.of_forall
    intro a
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change X a^2≤_
    have H:∀t:NNReal,|(F.1 (asepFiniteRangeMarkedJointRegularization D a t)).re|≤‖F‖:=fun _=>
      (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)
    have hB:|X a|≤2*‖F‖:=(abs_sub _ _).trans (by linarith [H (s+d),H s])
    nlinarith [mul_nonneg (sub_nonneg.mpr hB) (add_nonneg (mul_nonneg (by norm_num:0≤(2:ℝ)) (norm_nonneg F)) (abs_nonneg (X a))),sq_abs (X a)]
  have hM:Integrable (fun a=>M a^2) μ:=by
    apply Integrable.of_bound ((asepFiniteRangeMarkedEnvDynkinIncrementIntegrable D μ ρ p V g s d).aestronglyMeasurable.pow 2) ((2*‖F‖+(d:ℝ)*‖G‖)^2)
    apply Eventually.of_forall
    intro a
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change M a^2≤_
    have H:=asepFiniteRangeMarkedEnvDynkinIncrementBound D ρ p V g s d a
    change |M a|≤2*‖F‖+(d:ℝ)*‖G‖ at H
    have H0:0≤2*‖F‖+(d:ℝ)*‖G‖:=by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr H) (add_nonneg H0 (abs_nonneg (M a))),sq_abs (M a)]
  have hP:∀a,|M a^2-X a^2|≤ε*X a^2+(1+ε⁻¹)*(d:ℝ)^2*‖G‖^2:=by
    intro a
    change |(X a-I a)^2-X a^2|≤_
    have hI:=asepFiniteRangeMarkedSupIntegratedBound D G s d a
    have hG:0≤(d:ℝ)*‖G‖:=mul_nonneg d.2 (norm_nonneg _)
    have hI2:I a^2≤(d:ℝ)^2*‖G‖^2:=by
      nlinarith [mul_nonneg (sub_nonneg.mpr hI) (add_nonneg hG (abs_nonneg (I a))),sq_abs (I a)]
    exact (actualPalmSquarePerturbationBound (X a) (I a) ε hε).trans (by
      have H:=mul_le_mul_of_nonneg_left hI2 (by positivity:0≤1+ε⁻¹)
      nlinarith)
  change |(∫a,M a^2 ∂μ)-(∫a,X a^2 ∂μ)|≤_
  rw [←integral_sub hM hX,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hBound:Integrable (fun a=>ε*X a^2+(1+ε⁻¹)*(d:ℝ)^2*‖G‖^2) μ:=(hX.const_mul ε).add (integrable_const _)
  calc
    _≤∫a,ε*X a^2+(1+ε⁻¹)*(d:ℝ)^2*‖G‖^2 ∂μ:=
      integral_mono_ae (hM.sub hX).norm hBound (Eventually.of_forall fun a=>by change ‖M a^2-X a^2‖≤_;rw [Real.norm_eq_abs];exact hP a)
    _=_:=by rw [integral_add (hX.const_mul ε) (integrable_const _),integral_const_mul,integral_const];simp; rfl

#print axioms asepFiniteRangeMarkedEnvDynkinIncrementSquareError
end
end ASEPTwoPin
