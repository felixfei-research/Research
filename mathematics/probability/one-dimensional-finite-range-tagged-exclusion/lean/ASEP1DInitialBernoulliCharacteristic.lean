import ASEP1DInitialHeightRay
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem indepFun_integral_mul_complex {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ] (F G:α→ℂ)
    (hF:Measurable F) (hG:Measurable G) (h:IndepFun F G μ):
    (∫a,F a*G a∂μ)=(∫a,F a∂μ)*(∫a,G a∂μ):=by
  have E:=(indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable).mp h
  have hP:Measurable (fun a:α=>(F a,G a)):=hF.prodMk hG
  have hM:Measurable (fun q:ℂ × ℂ =>q.1*q.2):=measurable_fst.mul measurable_snd
  rw [←integral_map hP.aemeasurable hM.stronglyMeasurable.aestronglyMeasurable,E,integral_prod_mul (fun x:ℂ=>x) (fun x:ℂ=>x)]
  rw [integral_map hF.aemeasurable (show Measurable (fun x:ℂ=>x) from measurable_id).stronglyMeasurable.aestronglyMeasurable,integral_map hG.aemeasurable (show Measurable (fun x:ℂ=>x) from measurable_id).stronglyMeasurable.aestronglyMeasurable]
def initialBernoulliChar (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (x:ℤ) (w:ℝ):ℂ:=
  ∫η,asepCharacteristicPhase (w*labCenteredOcc ρ η x)∂palmMeasure ρ hρ hρ1
theorem initialBernoulliChar_norm (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (x:ℤ) (w:ℝ):
    ‖initialBernoulliChar ρ hρ hρ1 x w‖≤1:=by
  unfold initialBernoulliChar
  apply (norm_integral_le_integral_norm _).trans
  simp [asepCharacteristicPhaseNorm]
theorem initialBernoulliChar_product (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (w:ℤ→ℝ):
    (∫η,asepCharacteristicPhase (∑x∈V,w x*labCenteredOcc ρ η x)∂palmMeasure ρ hρ hρ1)=
      ∏x∈V,initialBernoulliChar ρ hρ hρ1 x (w x):=by
  classical
  induction V using Finset.induction_on with
  | empty => simp [asepCharacteristicPhase]
  | @insert x V hx ih =>
    let F:=fun η=>w x*labCenteredOcc ρ η x
    let G:=fun η=>∑y∈V,w y*labCenteredOcc ρ η y
    have hFM:Measurable F:=measurable_const.mul (labCenteredOcc_measurable ρ x)
    have hGM:Measurable G:=Finset.measurable_sum _ fun y _=>measurable_const.mul (labCenteredOcc_measurable ρ y)
    have hFS:orderCylinderSupport ({x}:Finset ℤ) F:=by
      intro η ξ he
      unfold F labCenteredOcc labOccReal
      rw [he x (by simp)]
    have hGS:orderCylinderSupport V G:=by
      intro η ξ he
      unfold G
      apply Finset.sum_congr rfl
      intro y hy
      unfold labCenteredOcc labOccReal
      rw [he y hy]
    have hdis:Disjoint ({x}:Finset ℤ) V:=by simp [hx]
    have HI:=lineCylinder_disjointIndep ρ hρ hρ1 _ _ hdis F G hFM hGM hFS hGS
    have H:=HI.comp asepCharacteristicPhaseContinuous.measurable asepCharacteristicPhaseContinuous.measurable
    simp_rw [Finset.sum_insert hx,asepCharacteristicPhaseAdd]
    change (∫η,asepCharacteristicPhase (F η)*asepCharacteristicPhase (G η)∂palmMeasure ρ hρ hρ1)=_
    rw [indepFun_integral_mul_complex _ (fun η=>asepCharacteristicPhase (F η)) (fun η=>asepCharacteristicPhase (G η)) (asepCharacteristicPhaseContinuous.measurable.comp hFM) (asepCharacteristicPhaseContinuous.measurable.comp hGM) H,Finset.prod_insert hx]
    exact congrArg₂ (·*·) rfl ih
#print axioms indepFun_integral_mul_complex
#print axioms initialBernoulliChar_norm
#print axioms initialBernoulliChar_product
end
end ASEP1D
