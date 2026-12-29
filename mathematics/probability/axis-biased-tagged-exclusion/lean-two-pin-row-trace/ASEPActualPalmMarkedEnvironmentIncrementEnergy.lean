import ASEPActualPalmMarkedEnvironmentEndpointEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 300000

theorem actualPalmSquarePerturbationBound (x y ε:ℝ) (hε:0<ε):
    |(x-y)^2-x^2|≤ε*x^2+(1+ε⁻¹)*y^2:=by
  have hh:2*|x*y|≤ε*x^2+ε⁻¹*y^2:=by
    rw [abs_mul,inv_mul_eq_div]
    have H:ε*(2 * (|x| * |y|))≤ε*(ε*x^2+y^2/ε):=by
      rw [mul_add,←mul_div_assoc,mul_comm ε (y^2),mul_div_cancel_right₀ _ hε.ne']
      rw [←sq_abs x,←sq_abs y]; nlinarith [sq_nonneg (ε*|x|-|y|)]
    exact le_of_mul_le_mul_left H hε
  rw [show (x-y)^2-x^2= y^2-2*(x*y) by ring]
  calc
    _≤|y^2|+|2*(x*y)|:=abs_sub _ _
    _≤_:=by rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))];linarith

theorem actualPalmMarkedEnvDynkinIncrementSquareError (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (s d:NNReal) (ε:ℝ) (hε:0<ε):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let F:=actualPalmMarkedEnvCylinder ρ V g
    let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
    let X:=fun a:ActualPalmMarkedRealTimePath=>(F.1 (actualPalmMarkedJointRegularization a (s+d))).re-(F.1 (actualPalmMarkedJointRegularization a s)).re
    |(∫a,(actualPalmMarkedEnvDynkinIncrement ρ p V g s d a)^2 ∂μ)-(∫a,(X a)^2 ∂μ)|≤
      ε*(∫a,(X a)^2 ∂μ)+(1+ε⁻¹)*(d:ℝ)^2*‖G‖^2:=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  let X:=fun a:ActualPalmMarkedRealTimePath=>(F.1 (actualPalmMarkedJointRegularization a (s+d))).re-(F.1 (actualPalmMarkedJointRegularization a s)).re
  let I:=actualPalmMarkedSupIntegrated G s d
  let M:=actualPalmMarkedEnvDynkinIncrement ρ p V g s d
  have hX:Integrable (fun a=>X a^2) μ:=by
    apply Integrable.of_bound (((actualPalmMarkedRegularizedSupRealIntegrable μ F (s+d)).sub (actualPalmMarkedRegularizedSupRealIntegrable μ F s)).aestronglyMeasurable.pow 2) ((2*‖F‖)^2)
    apply Eventually.of_forall
    intro a
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change X a^2≤_
    have H:∀t:NNReal,|(F.1 (actualPalmMarkedJointRegularization a t)).re|≤‖F‖:=fun _=>
      (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)
    have hB:|X a|≤2*‖F‖:=(abs_sub _ _).trans (by linarith [H (s+d),H s])
    nlinarith [mul_nonneg (sub_nonneg.mpr hB) (add_nonneg (mul_nonneg (by norm_num:0≤(2:ℝ)) (norm_nonneg F)) (abs_nonneg (X a))),sq_abs (X a)]
  have hM:Integrable (fun a=>M a^2) μ:=by
    apply Integrable.of_bound ((actualPalmMarkedEnvDynkinIncrementIntegrable μ ρ p V g s d).aestronglyMeasurable.pow 2) ((2*‖F‖+(d:ℝ)*‖G‖)^2)
    apply Eventually.of_forall
    intro a
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change M a^2≤_
    have H:=actualPalmMarkedEnvDynkinIncrementBound ρ p V g s d a
    change |M a|≤2*‖F‖+(d:ℝ)*‖G‖ at H
    have H0:0≤2*‖F‖+(d:ℝ)*‖G‖:=by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr H) (add_nonneg H0 (abs_nonneg (M a))),sq_abs (M a)]
  have hP:∀a,|M a^2-X a^2|≤ε*X a^2+(1+ε⁻¹)*(d:ℝ)^2*‖G‖^2:=by
    intro a
    change |(X a-I a)^2-X a^2|≤_
    have hI:=actualPalmMarkedSupIntegratedBound G s d a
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

#print axioms actualPalmSquarePerturbationBound
#print axioms actualPalmMarkedEnvDynkinIncrementSquareError
end
end ASEPTwoPin
