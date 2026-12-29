import ASEPActualPalmMarkedPhysicalDisplacementRemainder
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmMarkedSupIntegratedL2 (μ:Measure ActualPalmMarkedRealTimePath) [IsFiniteMeasure μ]
    (G:actualPalmMarkedSupClosure) (s T:NNReal):
    MemLp (actualPalmMarkedSupIntegrated G s T) 2 μ:=MemLp.of_bound
      (actualPalmMarkedSupIntegratedMeasurable G s T).aestronglyMeasurable ((T:ℝ)*‖G‖)
      (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact actualPalmMarkedSupIntegratedBound G s T a)

theorem actualPalmMarkedCylinderEndpointL2 (μ:Measure ActualPalmMarkedRealTimePath) [IsFiniteMeasure μ]
    (G:actualPalmMarkedSupClosure) (T:NNReal):
    MemLp (fun a=>(G.1 (actualPalmMarkedJointRegularization a T)).re) 2 μ:=MemLp.of_bound
      (Complex.continuous_re.measurable.comp ((actualPalmMarkedSupObservableMeasurable G).comp (actualPalmMarkedJointRegularizationMeasurable T))).stronglyMeasurable.aestronglyMeasurable ‖G‖
      (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) G.1 _))

theorem actualPalmMarkedCylinderEndpointSquareNorm (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal):
    (∫a,(((actualPalmMarkedEnvCylinder ρ V g).1 (actualPalmMarkedJointRegularization a T)).re)^2
      ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=‖actualPalmCylinderLp V g hg‖^2:=by
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  have H:=actualPalmMarkedEnvRealObsSquareNorm ρ hρ hρ1 p hp hpos F hReal T
  rw [actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hg] at H
  unfold actualPalmMarkedEnvRealObs at H
  simp_rw [actualPalmMarkedEnvCylinderEval]
  exact H

theorem actualPalmL2FourTermSquareBound {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (f g h j:Ω→ℝ) (hf:MemLp f 2 μ) (hg:MemLp g 2 μ) (hh:MemLp h 2 μ) (hj:MemLp j 2 μ):
    (∫a,(f a+g a-h a-j a)^2 ∂μ)≤4*((∫a,f a^2 ∂μ)+(∫a,g a^2 ∂μ)+(∫a,h a^2 ∂μ)+(∫a,j a^2 ∂μ)):=by
  have hF:Integrable (fun a=>f a^2) μ:=(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hG:Integrable (fun a=>g a^2) μ:=(memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hH:Integrable (fun a=>h a^2) μ:=(memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh
  have hJ:Integrable (fun a=>j a^2) μ:=(memLp_two_iff_integrable_sq hj.aestronglyMeasurable).mp hj
  have hE:MemLp (fun a=>f a+g a-h a-j a) 2 μ:=((hf.add hg).sub hh).sub hj
  have hA:Integrable (fun a=>(f a+g a-h a-j a)^2) μ:=(memLp_two_iff_integrable_sq hE.aestronglyMeasurable).mp hE
  have hS:Integrable (fun a=>f a^2+g a^2+h a^2+j a^2) μ:=((hF.add hG).add hH).add hJ
  have H:=integral_mono hA (hS.const_mul 4) (fun a=>by
    change (f a+g a-h a-j a)^2≤4*(f a^2+g a^2+h a^2+j a^2)
    nlinarith [sq_nonneg (f a-g a),sq_nonneg (f a+h a),sq_nonneg (f a+j a),sq_nonneg (g a+h a),sq_nonneg (g a+j a),sq_nonneg (h a-j a)])
  have hFG:Integrable (fun a=>f a^2+g a^2) μ:=hF.add hG
  have hFGH:Integrable (fun a=>f a^2+g a^2+h a^2) μ:=hFG.add hH
  rw [integral_const_mul,integral_add hFGH hJ,integral_add hFG hH,integral_add hF hG] at H
  exact H

theorem actualPalmMarkedPhysicalRemainderEnergyBound (lam ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal):
    (∫a,(actualPalmMarkedPhysicalCylinderRemainder lam ρ p k V g T a)^2
      ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)≤
      4*(lam^2*(T:ℝ)^2*‖actualPalmCylinderLp V g hg‖^2+2*‖actualPalmCylinderLp V g hg‖^2+
       (T:ℝ)^2*‖(lam:ℂ)•actualPalmCylinderLp V g hg-actualPalmCylinderGeneratorLp ρ p V g hg-actualPalmTaggedDriftCloud ρ p k‖^2):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let U:=actualPalmTaggedCylinderResidualSupport V
  let d:=actualPalmTaggedCylinderResidualCoeff lam ρ p k V g
  let G:=actualPalmMarkedEnvCylinder ρ U d
  let f:=fun a=>lam*actualPalmMarkedSupIntegrated F 0 T a
  let b:=fun a=>(F.1 (actualPalmMarkedJointRegularization a 0)).re
  let c:=fun a=>(F.1 (actualPalmMarkedJointRegularization a T)).re
  let e:=actualPalmMarkedSupIntegrated G 0 T
  have H:=actualPalmL2FourTermSquareBound μ f b c e ((actualPalmMarkedSupIntegratedL2 μ F 0 T).const_mul lam)
    (actualPalmMarkedCylinderEndpointL2 μ F 0) (actualPalmMarkedCylinderEndpointL2 μ F T) (actualPalmMarkedSupIntegratedL2 μ G 0 T)
  have hB:=actualPalmMarkedCylinderEndpointSquareNorm ρ hρ hρ1 p hp hpos V g hg hReal 0
  have hC:=actualPalmMarkedCylinderEndpointSquareNorm ρ hρ hρ1 p hp hpos V g hg hReal T
  have hD:=actualPalmMarkedSupIntegratedCylinderSquareBound ρ hρ hρ1 p hp hpos U d
    (actualPalmTaggedCylinderResidualSupportExact lam ρ p k V g hg) (actualPalmTaggedCylinderResidualRealEval lam ρ hρ hρ1 p k V g hg hReal) T
  rw [actualPalmTaggedCylinderResidualLp lam ρ p k V g hg] at hD
  have hF:=actualPalmMarkedSupIntegratedCylinderSquareBound ρ hρ hρ1 p hp hpos V g hg hReal T
  have hf':(∫a,(f a)^2 ∂μ)≤lam^2*(T:ℝ)^2*‖actualPalmCylinderLp V g hg‖^2:=by
    unfold f
    simp_rw [mul_pow]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hF (sq_nonneg _)).trans_eq (by ring)
  change (∫a,(actualPalmMarkedPhysicalCylinderRemainder lam ρ p k V g T a)^2 ∂μ)≤_
  have H':(∫a,(actualPalmMarkedPhysicalCylinderRemainder lam ρ p k V g T a)^2 ∂μ)≤
    4*((∫a,(f a)^2 ∂μ)+(∫a,(b a)^2 ∂μ)+(∫a,(c a)^2 ∂μ)+(∫a,(e a)^2 ∂μ)):=H
  apply H'.trans
  change (∫a,(b a)^2 ∂μ)=_ at hB
  change (∫a,(c a)^2 ∂μ)=_ at hC
  change (∫a,(e a)^2 ∂μ)≤_ at hD
  rw [hB,hC]
  linarith

#print axioms actualPalmMarkedSupIntegratedL2
#print axioms actualPalmMarkedCylinderEndpointL2
#print axioms actualPalmMarkedCylinderEndpointSquareNorm
#print axioms actualPalmL2FourTermSquareBound
#print axioms actualPalmMarkedPhysicalRemainderEnergyBound
end
end ASEPTwoPin
