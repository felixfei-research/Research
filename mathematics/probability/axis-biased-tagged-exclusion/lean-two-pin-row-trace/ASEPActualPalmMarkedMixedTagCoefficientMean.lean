import ASEPActualPalmMarkedMixedMartingaleExactEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section

theorem actualPalmPhysicalMixedTagMeanCoefficient (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    actualPalmPhysicalMixedTagMean ρ hρ hρ1 p i V g=
      p i*(actualPalmTaggedMarkOperator ρ (actualNearestTagKind i) g ∅).re:=by
  let j:=actualNearestTagKind i
  let W:=actualTagMarkCylinderSupport V j
  let d:=actualPalmTaggedMarkOperator ρ j g
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) W d
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  have hI:Integrable (fun η=>F.1 η) μ:=Integrable.of_bound (actualPalmSupObservableMeasurable F).stronglyMeasurable.aestronglyMeasurable ‖F‖
    (Eventually.of_forall fun η=>lp.norm_apply_le_norm (by simp) F.1 η)
  have hE:(∫η,F.1 η ∂μ)=d ∅:=
    actualPalmBernoulliCylinderIntegral ρ hρ hρ1 W d (actualPalmTaggedMarkOperatorSupport ρ V j g hG)
  have he:∀η,actualPalmTagGradientReal (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g) p i η=p i*(F.1 η).re:=by
    intro η
    unfold actualPalmTagGradientReal
    congr 1
    change _=(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W d η).re
    rw [actualPalmArrowTagUpdateIncrement,actualPalmTaggedMarkCylinderEval ρ hρ hρ1 V j g hG]
    rfl
  unfold actualPalmPhysicalMixedTagMean
  simp_rw [he]
  rw [integral_const_mul]
  change p i*(∫η,Complex.reCLM (F.1 η) ∂μ)=_
  rw [Complex.reCLM.integral_comp_comm hI,hE]
  rfl

#print axioms actualPalmPhysicalMixedTagMeanCoefficient
end
end ASEPTwoPin
