import ASEPFiniteRangeMarkedMixedRawEndpointHistory
import ASEPActualPalmMarkedMixedCompensatorLocalized
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepFiniteRangeMarkedMixedCompensatorLocalizedError (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (i:{z:Site // z∈D}) (V:Finset Site) (g:Finset Site→ℂ) (s d:NNReal) (S:Set (ASEPFiniteRangeMarkedRealTimePath D)) (ε:ℝ) (hε:0<ε):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
    let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
    let X:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re
    |(∫a in S,asepFiniteRangeMarkedCompensatedIncrement D p i s d a*asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a ∂μ)-
      (∫a in S,asepFiniteRangeMarkedRawInc D i s d a*X a ∂μ)|≤
      ε*(∫a,(X a)^2 ∂μ)+((p i*(1-ρ))*‖G‖+ε⁻¹*(p i)^2+p i*‖G‖)*(d:ℝ)^2:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  let X:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re
  let Q:=asepFiniteRangeMarkedRawInc D i s d
  let A:=asepFiniteRangeMarkedIntegratedRate D p i s d
  let I:=asepFiniteRangeMarkedSupIntegrated D G s d
  let N:=asepFiniteRangeMarkedCompensatedIncrement D p i s d
  let U:=asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d
  let B:ℝ:=(d:ℝ)*p i
  let C:ℝ:=(d:ℝ)*‖G‖
  have hX:Integrable X μ:=(asepFiniteRangeMarkedRegularizedSupRealIntegrable D μ F (s+d)).sub (asepFiniteRangeMarkedRegularizedSupRealIntegrable D μ F s)
  have hXB:∀a,|X a|≤2*‖F‖:=by
    intro a
    have H:∀t:NNReal,|(F.1 (asepFiniteRangeMarkedJointRegularization D a t)).re|≤‖F‖:=fun _=>
      (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)
    exact (abs_sub _ _).trans (by linarith [H (s+d),H s])
  have hX2:Integrable (fun a=>X a^2) μ:=by
    apply Integrable.of_bound (hX.aestronglyMeasurable.pow 2) ((2*‖F‖)^2)
    apply Eventually.of_forall
    intro a
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change X a^2≤_
    nlinarith [mul_nonneg (sub_nonneg.mpr (hXB a)) (add_nonneg (by positivity:0≤2*‖F‖) (abs_nonneg (X a))),sq_abs (X a)]
  have hQ:Integrable Q μ:=asepFiniteRangeMarkedRawIncIntegrable D ρ hρ hρ1 p hp i s d
  have hDX:Integrable (fun a=>Q a*X a) μ:=by
    apply (hQ.norm.mul_const (2*‖F‖)).mono'
    · exact hQ.aestronglyMeasurable.mul hX.aestronglyMeasurable
    · exact Eventually.of_forall fun a=>by rw [norm_mul,Real.norm_eq_abs (X a)];exact mul_le_mul_of_nonneg_left (hXB a) (norm_nonneg _)
  have hN:MemLp N 2 μ:=(memLp_congr_ae (asepFiniteRangeMarkedCompensatedCountIncrementAE D ρ hρ hρ1 p hp i s d)).mp
    ((asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i (s+d)).sub (asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i s))
  have hU:MemLp U 2 μ:=by
    have HE:(fun a=>asepFiniteRangeMarkedEnvMartingale D ρ p V g (s+d) a-asepFiniteRangeMarkedEnvMartingale D ρ p V g s a)=ᶠ[ae μ] U:=by
      filter_upwards [asepFiniteRangeMarkedEnvMartingaleIncrementAE D ρ hρ hρ1 p hp hpos V g] with a ha
      exact ha s d
    exact (memLp_congr_ae HE).mp ((asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g (s+d)).sub
      (asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g s))
  have hNU:Integrable (fun a=>N a*U a) μ:=hN.integrable_mul hU
  have he:∀a,|N a*U a-Q a*X a|≤Q a*C+ε*X a^2+ε⁻¹*B^2+B*C:=by
    intro a
    have hD0:0≤Q a:=(asepFiniteRangeMarkedRawIncIndicatorLe D i s d a).1.trans (asepFiniteRangeMarkedRawIncIndicatorLe D i s d a).2
    have hA:=asepFiniteRangeMarkedIntegratedRateBounds D p hp i s d a
    have hI:=asepFiniteRangeMarkedSupIntegratedBound D G s d a
    exact actualPalmMixedCompensatorAlgebraBound (Q a) (A a) (X a) (I a) B C ε hD0 hA.1 hA.2 hI hε
  change |(∫a in S,N a*U a ∂μ)-(∫a in S,Q a*X a ∂μ)|≤_
  rw [←integral_sub hNU.integrableOn hDX.integrableOn,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hBound:Integrable (fun a=>Q a*C+ε*X a^2+ε⁻¹*B^2+B*C) μ:=
    (((hQ.mul_const C).add (hX2.const_mul ε)).add (integrable_const _)).add (integrable_const _)
  calc
    _≤∫a in S,Q a*C+ε*X a^2+ε⁻¹*B^2+B*C ∂μ:=integral_mono_ae (hNU.sub hDX).integrableOn.norm hBound.integrableOn (Eventually.of_forall fun a=>by
      change ‖N a*U a-Q a*X a‖≤_
      rw [Real.norm_eq_abs];exact he a)
    _≤∫a,Q a*C+ε*X a^2+ε⁻¹*B^2+B*C ∂μ:=setIntegral_le_integral hBound (Eventually.of_forall fun a=>by
      have hd0:0≤Q a:= (asepFiniteRangeMarkedRawIncIndicatorLe D i s d a).1.trans (asepFiniteRangeMarkedRawIncIndicatorLe D i s d a).2
      have hB0:0≤B:=mul_nonneg d.2 (hp i)
      have hC0:0≤C:=by unfold C;positivity
      exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hd0 hC0) (mul_nonneg hε.le (sq_nonneg _))) (mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg _))) (mul_nonneg hB0 hC0))
    _=(∫a,Q a ∂μ)*C+ε*(∫a,X a^2 ∂μ)+ε⁻¹*B^2+B*C:=by
      have H:Integrable (fun a=>Q a*C+ε*X a^2) μ:=(hQ.mul_const C).add (hX2.const_mul ε)
      have H':Integrable (fun a=>Q a*C+ε*X a^2+ε⁻¹*B^2) μ:=H.add (integrable_const _)
      rw [integral_add H' (integrable_const _),integral_add H (integrable_const _),integral_add (hQ.mul_const C) (hX2.const_mul ε),
        integral_mul_const,integral_const_mul,integral_const,integral_const,measureReal_univ_eq_one,one_smul,one_smul]
    _=_:=by
      unfold Q asepFiniteRangeMarkedRawInc
      rw [asepFiniteRangeMarkedCountIncrementMean D hD ρ hρ hρ1 p hp i s d]
      dsimp [B,C,X,F,G,μ]
      ring


#print axioms asepFiniteRangeMarkedMixedCompensatorLocalizedError
end
end ASEPTwoPin
