import ASEPActualPalmMarkedCylinderBracketMean
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmCylinderCenteredCoeff (g:Finset Site→ℂ) (B:Finset Site):ℂ:=g B-(if B=∅ then g ∅ else 0)

theorem actualPalmCylinderCenteredCoeffSupport (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆V→actualPalmCylinderCenteredCoeff g B=0:=by
  intro B hB
  have hn:B≠∅:=fun he=>hB (he ▸ Finset.empty_subset _)
  simp [actualPalmCylinderCenteredCoeff,hg B hB,hn]

theorem actualPalmCylinderCenteredCoeffEval (ρ χ:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool):
    actualCylinderEval ρ χ V (actualPalmCylinderCenteredCoeff g) η=actualCylinderEval ρ χ V g η-g ∅:=by
  unfold actualPalmCylinderCenteredCoeff
  rw [actualCylinderEvalSub]
  congr 1
  unfold actualCylinderEval
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro B hB hn
    simp [hn]
  · simp

theorem actualPalmCylinderRealMeanImaginaryZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    (g ∅).im=0:=by
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  have hI:Integrable (fun η=>F.1 η) μ:=Integrable.of_bound
    (actualPalmSupObservableMeasurable F).stronglyMeasurable.aestronglyMeasurable ‖F‖
    (Eventually.of_forall fun η=>lp.norm_apply_le_norm (by simp) F.1 η)
  have H:(∫η,F.1 η ∂μ)=g ∅:=(actualPalmSupObservableIntegral ρ hρ hρ1 F).trans (actualPalmSupMeanCylinder ρ hρ hρ1 V g hg)
  rw [←H]
  change Complex.imCLM (∫η,F.1 η ∂μ)=0
  rw [←Complex.imCLM.integral_comp_comm hI]
  have hE:∀η:ActualPalmConfig,Complex.imCLM (F.1 η)=0:=hR
  simp_rw [hE,integral_zero]

theorem actualPalmCylinderCenteredCoefficientZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0):
    actualPalmSupClosureL2Map ρ hρ hρ1 (actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V (actualPalmCylinderCenteredCoeff g)) ∅=0:=by
  rw [actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (actualPalmCylinderCenteredCoeffSupport V g hg)]
  change actualPalmCylinderCenteredCoeff g ∅=0
  simp [actualPalmCylinderCenteredCoeff]

#print axioms actualPalmCylinderCenteredCoeffSupport
#print axioms actualPalmCylinderCenteredCoeffEval
#print axioms actualPalmCylinderRealMeanImaginaryZero
#print axioms actualPalmCylinderCenteredCoefficientZero
end
end ASEPTwoPin
