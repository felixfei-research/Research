import ASEPFiniteRangeMarkedEnvMartingaleOrthogonality
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedEnvCylinderEndpointSquare (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (s d:NNReal):
    let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
    let f:=actualPalmCylinderLp V g hG
    (∫a,((F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re)^2
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      2*(‖f‖^2-asepFiniteRangeHilbertCovariance ρ hρ hρ1 D hD p hp hpos f d):=by
  dsimp only
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let U:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  let f:=actualPalmCylinderLp V g hG
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  have hR:∀η,(U.1 η).im=0:=hReal
  have hU:actualPalmSupClosureL2Map ρ hρ hρ1 U=f:=actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hG
  have he:∀a t,(F.1 (asepFiniteRangeMarkedJointRegularization D a t)).re=asepFiniteRangeMarkedEnvRealObs D U a t:=by
    intro a t;rw [asepFiniteRangeMarkedEnvCylinderEval];rfl
  change (∫a,((F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re)^2 ∂μ)=_
  simp_rw [he]
  let X:=fun a=>asepFiniteRangeMarkedEnvRealObs D U a (s+d)
  let Y:=fun a=>asepFiniteRangeMarkedEnvRealObs D U a s
  have hI:∀t:NNReal,MemLp (fun a=>asepFiniteRangeMarkedEnvRealObs D U a t) 2 μ:=by
    intro t
    apply (memLp_two_iff_integrable_sq (asepFiniteRangeMarkedEnvRealObsMeasurable D U t).stronglyMeasurable.aestronglyMeasurable).mpr
    apply Integrable.of_bound ((asepFiniteRangeMarkedEnvRealObsMeasurable D U t).stronglyMeasurable.aestronglyMeasurable.pow 2) (‖U‖^2)
    apply Eventually.of_forall
    intro a
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change asepFiniteRangeMarkedEnvRealObs D U a t ^2≤‖U‖^2
    have H:=asepFiniteRangeMarkedEnvRealObsBound D U a t
    nlinarith [mul_nonneg (sub_nonneg.mpr H) (add_nonneg (norm_nonneg U) (abs_nonneg (asepFiniteRangeMarkedEnvRealObs D U a t))),sq_abs (asepFiniteRangeMarkedEnvRealObs D U a t)]
  have hX:Integrable (fun a=>X a^2) μ:=(memLp_two_iff_integrable_sq (hI (s+d)).aestronglyMeasurable).mp (hI (s+d))
  have hY:Integrable (fun a=>Y a^2) μ:=(memLp_two_iff_integrable_sq (hI s).aestronglyMeasurable).mp (hI s)
  have hXY:Integrable (fun a=>X a*Y a) μ:=(hI (s+d)).integrable_mul (hI s)
  have hXX:∀t:NNReal,(∫a,(asepFiniteRangeMarkedEnvRealObs D U a t)^2 ∂μ)=‖f‖^2:=by
    intro t
    simp_rw [pow_two]
    rw [asepFiniteRangeMarkedEnvRealObsCovariance ρ hρ hρ1 D hD p hp hpos U hR t t,hU,sub_self,abs_zero]
    unfold asepFiniteRangeHilbertCovariance
    rw [asepFiniteRangeHilbertSemigroupRealEq ρ hρ hρ1 D hD p hp 0 le_rfl,asepFiniteRangeHilbertSemigroupZero]
    simpa only [pow_two] using (inner_self_eq_norm_sq (𝕜:=ℂ) f)
  have hC:(∫a,X a*Y a ∂μ)=asepFiniteRangeHilbertCovariance ρ hρ hρ1 D hD p hp hpos f d:=by
    unfold X Y
    rw [asepFiniteRangeMarkedEnvRealObsCovariance ρ hρ hρ1 D hD p hp hpos U hR (s+d) s,hU,NNReal.coe_add]
    rw [show (s:ℝ)-((s:ℝ)+(d:ℝ))=-(d:ℝ) by ring,abs_neg,abs_of_nonneg (show 0≤(d:ℝ) from d.2)]
  change (∫a,(X a-Y a)^2 ∂μ)=_
  calc
    _=∫a,X a^2+Y a^2-2*(X a*Y a) ∂μ:=integral_congr_ae (Eventually.of_forall fun a=>by ring)
    _=(∫a,X a^2 ∂μ)+(∫a,Y a^2 ∂μ)-2*(∫a,X a*Y a ∂μ):=by
      have hsum:Integrable (fun a=>X a^2+Y a^2) μ:=hX.add hY
      rw [integral_sub hsum (hXY.const_mul 2),integral_add hX hY,integral_const_mul]
    _=_:=by rw [hC,show (∫a,X a^2 ∂μ)=‖f‖^2 from hXX _,show (∫a,Y a^2 ∂μ)=‖f‖^2 from hXX _];ring

theorem asepFiniteRangeMarkedEnvCylinderEndpointEnergyError (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (s d:NNReal):
    let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
    let f:=actualPalmCylinderLp V g hG
    let Lf:=asepFiniteRangeCylinderGeneratorLp ρ D p V g hG
    let V1:=asepFiniteRangeCylinderSupport D V
    let g1:=asepFiniteRangeCylinderGenerator ρ D p V g
    let M:=actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderSupport D V1) (asepFiniteRangeCylinderGenerator ρ D p V1 g1)
    |(∫a,((F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re)^2
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)-(-2*(inner ℂ f Lf).re)*(d:ℝ)|≤‖f‖*M*(d:ℝ)^2:=by
  dsimp only
  rw [asepFiniteRangeMarkedEnvCylinderEndpointSquare D hD ρ hρ hρ1 p hp hpos V g hG hReal s d]
  let f:=actualPalmCylinderLp V g hG
  let Lf:=asepFiniteRangeCylinderGeneratorLp ρ D p V g hG
  let R:=asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp d d.2 f-f-(d:ℝ)•Lf
  have H:=asepFiniteRangeHilbertCylinderQuadratic ρ hρ hρ1 D hD p hp hpos V g hG d d.2
  have he:2*(‖f‖^2-asepFiniteRangeHilbertCovariance ρ hρ hρ1 D hD p hp hpos f d)-(-2*(inner ℂ f Lf).re)*(d:ℝ)=
    -2*(inner ℂ f R).re:=by
    unfold asepFiniteRangeHilbertCovariance R
    change 2*(‖f‖^2-(inner ℂ f (asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp d f)).re)-_=_
    rw [asepFiniteRangeHilbertSemigroupRealEq ρ hρ hρ1 D hD p hp d d.2]
    rw [inner_sub_right,inner_sub_right,inner_self_eq_norm_sq_to_K]
    rw [show (d:ℝ)•Lf=((d:ℝ):ℂ)•Lf by rfl,inner_smul_right]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hcast: ((algebraMap ℝ ℂ ‖f‖)^2).re=‖f‖^2:=by
      change (((‖f‖:ℝ):ℂ)^2).re=_
      rw [←Complex.ofReal_pow,Complex.ofReal_re]
    rw [hcast]
    ring
  change |2*(‖f‖^2-asepFiniteRangeHilbertCovariance ρ hρ hρ1 D hD p hp hpos f d)-(-2*(inner ℂ f Lf).re)*(d:ℝ)|≤_
  rw [he,abs_mul,abs_neg,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  have hB:|(inner ℂ f R).re|≤‖f‖*‖R‖:=(Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  apply (mul_le_mul_of_nonneg_left hB (by norm_num)).trans
  have hH:=mul_le_mul_of_nonneg_left H (mul_nonneg (by norm_num:0≤(2:ℝ)) (norm_nonneg f))
  convert hH using 1 <;> dsimp [R,f,Lf] <;> ring

#print axioms asepFiniteRangeMarkedEnvCylinderEndpointSquare
#print axioms asepFiniteRangeMarkedEnvCylinderEndpointEnergyError
end
end ASEPTwoPin
