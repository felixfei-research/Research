import ASEPActualPalmMarkedRawPredictableBracket
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmSupBernoulliNormSquareIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSupClosure):
    (∫η,‖F.1 η‖^2 ∂actualPalmBernoulliMeasure ρ hρ hρ1)=‖actualPalmSupClosureL2Map ρ hρ hρ1 F‖^2:=by
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  let G:=actualPalmSupNormSquare F
  have hI:Integrable (fun η=>G.1 η) μ:=Integrable.of_bound (actualPalmSupObservableMeasurable G).stronglyMeasurable.aestronglyMeasurable ‖G‖
    (Eventually.of_forall fun η=>lp.norm_apply_le_norm (by simp) G.1 η)
  change (∫η,Complex.reCLM (G.1 η) ∂μ)=_
  rw [Complex.reCLM.integral_comp_comm hI,actualPalmSupObservableIntegral]
  exact actualPalmSupMeanNormSquare ρ hρ hρ1 F

theorem actualPalmSupBernoulliRealInner (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F G:actualPalmCylinderSupClosure):
    (∫η,(star (F.1 η)*G.1 η).re ∂actualPalmBernoulliMeasure ρ hρ hρ1)=
      (inner ℂ (actualPalmSupClosureL2Map ρ hρ hρ1 F) (actualPalmSupClosureL2Map ρ hρ hρ1 G)).re:=by
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  have hi (H:actualPalmCylinderSupClosure):Integrable (fun η=>‖H.1 η‖^2) μ:=Integrable.of_bound
    ((actualPalmSupObservableMeasurable H).norm.pow_const 2).stronglyMeasurable.aestronglyMeasurable (‖H‖^2)
    (Eventually.of_forall fun η=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by simp) H.1 η) 2)
  have hP:Integrable (fun η=>(star (F.1 η)*G.1 η).re) μ:=Integrable.of_bound
    (Complex.continuous_re.measurable.comp ((Complex.continuous_conj.measurable.comp (actualPalmSupObservableMeasurable F)).mul (actualPalmSupObservableMeasurable G))).stronglyMeasurable.aestronglyMeasurable (‖F‖*‖G‖)
    (Eventually.of_forall fun η=>by apply (Complex.abs_re_le_norm _).trans;rw [norm_mul,norm_star];exact mul_le_mul (lp.norm_apply_le_norm (by simp) F.1 η) (lp.norm_apply_le_norm (by simp) G.1 η) (norm_nonneg _) (norm_nonneg _))
  have hE:∀η,‖(F+G:actualPalmCylinderSupClosure).1 η‖^2=‖F.1 η‖^2+2*(star (F.1 η)*G.1 η).re+‖G.1 η‖^2:=by
    intro η
    change ‖F.1 η+G.1 η‖^2=_
    rw [Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re]
    simp
    ring
  have H:=actualPalmSupBernoulliNormSquareIntegral ρ hρ hρ1 (F+G)
  simp_rw [hE] at H
  let f:=fun η:Site→Bool=>‖F.1 η‖^2
  let g:=fun η:Site→Bool=>‖G.1 η‖^2
  let z:=fun η:Site→Bool=>(star (F.1 η)*G.1 η).re
  have H1:Integrable f μ:=hi F
  have H2:Integrable g μ:=hi G
  have H3:Integrable (fun η=>2*z η) μ:=hP.const_mul 2
  have hh:(∫η,f η+2*z η+g η ∂μ)=(∫η,f η ∂μ)+2*(∫η,z η ∂μ)+(∫η,g η ∂μ):=by
    calc
      _=(∫η,(f+(fun η=>2*z η)) η ∂μ)+(∫η,g η ∂μ):=integral_add (H1.add H3) H2
      _=(∫η,f η ∂μ)+(∫η,2*z η ∂μ)+(∫η,g η ∂μ):=congrArg (fun r:ℝ=>r+(∫η,g η ∂μ)) (integral_add H1 H3)
      _=_:=by rw [integral_const_mul]
  change (∫η,f η+2*z η+g η ∂μ)=_ at H
  rw [hh] at H
  change (∫η,‖F.1 η‖^2 ∂μ)+2*(∫η,z η ∂μ)+(∫η,‖G.1 η‖^2 ∂μ)=_ at H
  rw [actualPalmSupBernoulliNormSquareIntegral ρ hρ hρ1 F,actualPalmSupBernoulliNormSquareIntegral ρ hρ hρ1 G,map_add,norm_add_sq (𝕜:=ℂ)] at H
  change ‖actualPalmSupClosureL2Map ρ hρ hρ1 F‖^2+2*(∫η,z η ∂μ)+‖actualPalmSupClosureL2Map ρ hρ hρ1 G‖^2=‖actualPalmSupClosureL2Map ρ hρ hρ1 F‖^2+2*(inner ℂ (actualPalmSupClosureL2Map ρ hρ hρ1 F) (actualPalmSupClosureL2Map ρ hρ hρ1 G)).re+‖actualPalmSupClosureL2Map ρ hρ hρ1 G‖^2 at H
  change (∫η,z η ∂μ)=_
  linarith only [H]

#print axioms actualPalmSupBernoulliNormSquareIntegral
#print axioms actualPalmSupBernoulliRealInner
end
end ASEPTwoPin
