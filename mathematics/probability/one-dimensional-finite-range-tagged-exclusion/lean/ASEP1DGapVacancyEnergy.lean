import ASEP1DGapVacancyWeight
import ASEP1DPureGapGeneratorInvariant
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem gapVacancyWeight_measurable:Measurable gapVacancyWeight:=by
  unfold gapVacancyWeight
  apply Measurable.ite ((measurableSet_singleton _).preimage (measurable_pi_apply _))
  · exact (Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply (-1:ℤ))) measurable_const measurable_const).add
      (Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply (1:ℤ))) measurable_const measurable_const)
  · exact measurable_const
theorem gapVacancyEnergy_identity (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:(ℤ→ℕ)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀g,|F g|≤C):
    (∫g,gapVacancyWeight g*(F (gapShift 1 g)-F g)^2 ∂gapIntegerMeasure ρ hρ hρ1)=
      (∫η in tagVacancyPatternLeft,adjacentAnchorCost (F ∘ gapSequence) η ∂palmMeasure ρ hρ hρ1)+
      (∫η in tagVacancyPatternRight,adjacentAnchorCost (F ∘ gapSequence) η ∂palmMeasure ρ hρ hρ1):=by
  let μ:=palmMeasure ρ hρ hρ1
  let ν:=gapIntegerMeasure ρ hρ hρ1
  let G:=F ∘ gapSequence
  have hSM:Measurable (gapShift 1):=measurable_pi_lambda _ fun j=>measurable_pi_apply _
  have hW:Measurable (fun g=>gapVacancyWeight g*(F (gapShift 1 g)-F g)^2):=gapVacancyWeight_measurable.mul (((hF.comp hSM).sub hF).pow_const 2)
  rw [←gapSequence_product ρ hρ hρ1,integral_map gapSequence_measurable.aemeasurable hW.aestronglyMeasurable]
  have H:(fun η=>gapVacancyWeight (gapSequence η)*(F (gapShift 1 (gapSequence η))-F (gapSequence η))^2)=ᵐ[μ]
        (fun η=>tagVacancyPatternLeft.indicator (adjacentAnchorCost G) η+tagVacancyPatternRight.indicator (adjacentAnchorCost G) η):=by
    filter_upwards [ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η hR hL
    have hη:labTwoSided η:=⟨hR,hL⟩
    have he:gapShift 1 (gapSequence η)=gapSequence (orderReroot η 1):=funext fun j=>(gapSequence_reroot η 1 j hR hL).symm
    rw [gapVacancyWeight_patterns η hη,he,add_mul]
    change tagVacancyPatternLeft.indicator (fun _=>(1:ℝ)) η * adjacentAnchorCost G η+
      tagVacancyPatternRight.indicator (fun _=>(1:ℝ)) η * adjacentAnchorCost G η=_
    by_cases hL:η∈tagVacancyPatternLeft<;>by_cases hR:η∈tagVacancyPatternRight<;>simp [hL,hR]
  haveI:IsProbabilityMeasure μ:=by unfold μ;infer_instance
  have hI:Integrable (adjacentAnchorCost G) μ:=Integrable.of_bound (adjacentAnchorCost_measurable G (hF.comp gapSequence_measurable)).stronglyMeasurable.aestronglyMeasurable ((2*C)^2)
    (Eventually.of_forall fun η=>by rw [Real.norm_eq_abs,abs_of_nonneg (adjacentAnchorCost_bound G C (fun η=>hC _) η).1];exact (adjacentAnchorCost_bound G C (fun η=>hC _) η).2)
  rw [integral_congr_ae H,integral_add (hI.indicator tagVacancyPatternLeft_measurable) (hI.indicator tagVacancyPatternRight_measurable),
    integral_indicator tagVacancyPatternLeft_measurable,integral_indicator tagVacancyPatternRight_measurable]
#print axioms gapVacancyWeight_measurable
#print axioms gapVacancyEnergy_identity
end
end ASEP1D
