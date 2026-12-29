import ASEPActualPalmMarkedMixedMartingaleEnergyAdd
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 300000

theorem actualPalmYoungAbsMul (x y ε:ℝ) (hε:0<ε):|x*y|≤ε*x^2+ε⁻¹*y^2:=by
  have hh:2*|x*y|≤ε*x^2+ε⁻¹*y^2:=by
    rw [abs_mul,inv_mul_eq_div]
    have H:ε*(2 * (|x| * |y|))≤ε*(ε*x^2+y^2/ε):=by
      rw [mul_add,←mul_div_assoc,mul_comm ε (y^2),mul_div_cancel_right₀ _ hε.ne']
      rw [←sq_abs x,←sq_abs y];nlinarith [sq_nonneg (ε*|x|-|y|)]
    exact le_of_mul_le_mul_left H hε
  linarith [abs_nonneg (x*y)]

theorem actualPalmMixedCompensatorAlgebraBound (D A X I B C ε:ℝ) (hD:0≤D) (hA:0≤A) (hAB:A≤B)
    (hI:|I|≤C) (hε:0<ε):
    |(D-A)*(X-I)-D*X|≤D*C+ε*X^2+ε⁻¹*B^2+B*C:=by
  have hB:0≤B:=hA.trans hAB
  have hC:0≤C:=(abs_nonneg _).trans hI
  rw [show (D-A)*(X-I)-D*X=-(D*I)-(A*X)+A*I by ring]
  calc
    _≤|-(D*I)-(A*X)|+|A*I|:=abs_add_le _ _
    _≤|D*I|+|A*X|+|A*I|:=add_le_add_right (by simpa only [abs_neg] using abs_sub (-(D*I)) (A*X)) _
    _≤D*C+(ε*X^2+ε⁻¹*A^2)+B*C:=by
      have H1:|D*I|≤D*C:=by rw [abs_mul,abs_of_nonneg hD];exact mul_le_mul_of_nonneg_left hI hD
      have H2:|A*X|≤ε*X^2+ε⁻¹*A^2:=by rw [mul_comm A X];exact actualPalmYoungAbsMul X A ε hε
      have H3:|A*I|≤B*C:=by rw [abs_mul,abs_of_nonneg hA];exact mul_le_mul hAB hI (abs_nonneg _) hB
      linarith
    _≤_:=by
      have H:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hAB 2) (inv_nonneg.mpr hε.le)
      linarith

theorem actualPalmMarkedMixedCompensatorIntegralError (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ) (s d:NNReal) (ε:ℝ) (hε:0<ε):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let F:=actualPalmMarkedEnvCylinder ρ V g
    let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
    let X:=fun a:ActualPalmMarkedRealTimePath=>(F.1 (actualPalmMarkedJointRegularization a (s+d))).re-(F.1 (actualPalmMarkedJointRegularization a s)).re
    |(∫a,actualPalmMarkedCompensatedIncrement p i s d a*actualPalmMarkedEnvDynkinIncrement ρ p V g s d a ∂μ)-
      (∫a,actualPalmMarkedRawInc i s d a*X a ∂μ)|≤
      ε*(∫a,(X a)^2 ∂μ)+((p i*(1-ρ))*‖G‖+ε⁻¹*(p i)^2+p i*‖G‖)*(d:ℝ)^2:=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  let X:=fun a:ActualPalmMarkedRealTimePath=>(F.1 (actualPalmMarkedJointRegularization a (s+d))).re-(F.1 (actualPalmMarkedJointRegularization a s)).re
  let D:=actualPalmMarkedRawInc i s d
  let A:=actualPalmMarkedIntegratedRate p i s d
  let I:=actualPalmMarkedSupIntegrated G s d
  let N:=actualPalmMarkedCompensatedIncrement p i s d
  let U:=actualPalmMarkedEnvDynkinIncrement ρ p V g s d
  let B:ℝ:=(d:ℝ)*p i
  let C:ℝ:=(d:ℝ)*‖G‖
  have hX:Integrable X μ:=(actualPalmMarkedRegularizedSupRealIntegrable μ F (s+d)).sub (actualPalmMarkedRegularizedSupRealIntegrable μ F s)
  have hXB:∀a,|X a|≤2*‖F‖:=by
    intro a
    have H:∀t:NNReal,|(F.1 (actualPalmMarkedJointRegularization a t)).re|≤‖F‖:=fun _=>
      (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)
    exact (abs_sub _ _).trans (by linarith [H (s+d),H s])
  have hX2:Integrable (fun a=>X a^2) μ:=by
    apply Integrable.of_bound (hX.aestronglyMeasurable.pow 2) ((2*‖F‖)^2)
    apply Eventually.of_forall
    intro a
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change X a^2≤_
    nlinarith [mul_nonneg (sub_nonneg.mpr (hXB a)) (add_nonneg (by positivity:0≤2*‖F‖) (abs_nonneg (X a))),sq_abs (X a)]
  have hD:Integrable D μ:=actualPalmMarkedRawIncIntegrable ρ hρ hρ1 p hp hpos i s d
  have hDX:Integrable (fun a=>D a*X a) μ:=by
    apply (hD.norm.mul_const (2*‖F‖)).mono'
    · exact hD.aestronglyMeasurable.mul hX.aestronglyMeasurable
    · exact Eventually.of_forall fun a=>by rw [norm_mul,Real.norm_eq_abs (X a)];exact mul_le_mul_of_nonneg_left (hXB a) (norm_nonneg _)
  have hN:MemLp N 2 μ:=(memLp_congr_ae (actualPalmMarkedCompensatedCountIncrementAE ρ hρ hρ1 p hp hpos i s d)).mp
    ((actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i (s+d)).sub (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i s))
  have hU:MemLp U 2 μ:=by
    have HE:(fun a=>actualPalmMarkedEnvMartingale ρ p V g (s+d) a-actualPalmMarkedEnvMartingale ρ p V g s a)=ᶠ[ae μ] U:=by
      filter_upwards [actualPalmMarkedEnvMartingaleIncrementAE ρ hρ hρ1 p hp hpos V g] with a ha
      exact ha s d
    exact (memLp_congr_ae HE).mp ((actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g (s+d)).sub
      (actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g s))
  have hNU:Integrable (fun a=>N a*U a) μ:=hN.integrable_mul hU
  have he:∀a,|N a*U a-D a*X a|≤D a*C+ε*X a^2+ε⁻¹*B^2+B*C:=by
    intro a
    have hD0:0≤D a:=(actualPalmMarkedRawIncIndicatorLe i s d a).1.trans (actualPalmMarkedRawIncIndicatorLe i s d a).2
    have hA:=actualPalmMarkedIntegratedRateBounds p hp i s d a
    have hI:=actualPalmMarkedSupIntegratedBound G s d a
    exact actualPalmMixedCompensatorAlgebraBound (D a) (A a) (X a) (I a) B C ε hD0 hA.1 hA.2 hI hε
  change |(∫a,N a*U a ∂μ)-(∫a,D a*X a ∂μ)|≤_
  rw [←integral_sub hNU hDX,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hBound:Integrable (fun a=>D a*C+ε*X a^2+ε⁻¹*B^2+B*C) μ:=
    (((hD.mul_const C).add (hX2.const_mul ε)).add (integrable_const _)).add (integrable_const _)
  calc
    _≤∫a,D a*C+ε*X a^2+ε⁻¹*B^2+B*C ∂μ:=integral_mono_ae (hNU.sub hDX).norm hBound (Eventually.of_forall fun a=>by
      change ‖N a*U a-D a*X a‖≤_
      rw [Real.norm_eq_abs];exact he a)
    _=(∫a,D a ∂μ)*C+ε*(∫a,X a^2 ∂μ)+ε⁻¹*B^2+B*C:=by
      have H:Integrable (fun a=>D a*C+ε*X a^2) μ:=(hD.mul_const C).add (hX2.const_mul ε)
      have H':Integrable (fun a=>D a*C+ε*X a^2+ε⁻¹*B^2) μ:=H.add (integrable_const _)
      rw [integral_add H' (integrable_const _),integral_add H (integrable_const _),integral_add (hD.mul_const C) (hX2.const_mul ε),
        integral_mul_const,integral_const_mul,integral_const,integral_const,measureReal_univ_eq_one,one_smul,one_smul]
    _=_:=by
      unfold D actualPalmMarkedRawInc
      rw [actualPalmMarkedCountIncrementMean ρ hρ hρ1 p hp hpos i s d]
      dsimp [B,C,X,F,G,μ]
      ring

#print axioms actualPalmYoungAbsMul
#print axioms actualPalmMixedCompensatorAlgebraBound
#print axioms actualPalmMarkedMixedCompensatorIntegralError
end
end ASEPTwoPin
