import ASEP1DLocalAnchorPullbackEnergy
import ASEP1DGeneralRankLocalEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem localAnchorVacancy_pullbackEnergy_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (L:ℤ) (hL:0≤L) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (E:Set (ℤ→Bool)) (hE:MeasurableSet E) (T:(ℤ→Bool)→(ℤ→Bool)) (hT:Measurable T)
    (hDom:Measure.map T ((palmMeasure ρ hρ hρ1).restrict E)≤palmMeasure ρ hρ hρ1)
    (hLoc:∀η∈E,T η∈anchorVacancySet L):
    δ*(∫η in E,adjacentAnchorCost F (T η) ∂palmMeasure ρ hρ hρ1)≤
      generalRankCost S p δ L*markedFiniteEnergy ρ hρ hρ1 S p (generalRankRadius S p δ L) F:=by
  let μ:=palmMeasure ρ hρ hρ1
  let A:=anchorVacancySet L
  let G:=adjacentAnchorCost F
  have hA:=anchorVacancySet_measurable L
  haveI:IsProbabilityMeasure μ:=by unfold μ;infer_instance
  have hG:Measurable G:=adjacentAnchorCost_measurable F hF
  have hI:Integrable G μ:=Integrable.of_bound hG.stronglyMeasurable.aestronglyMeasurable ((2*C)^2)
    (Eventually.of_forall fun η=>by rw [Real.norm_eq_abs,abs_of_nonneg (adjacentAnchorCost_bound F C hC η).1];exact (adjacentAnchorCost_bound F C hC η).2)
  have hEQ:G∘T=ᵐ[μ.restrict E] (A.indicator G)∘T:=by
    apply (ae_restrict_iff' hE).mpr
    apply Eventually.of_forall
    intro η hη
    exact (Set.indicator_of_mem (hLoc η hη) _).symm
  have H:(∫η in E,G (T η) ∂μ)≤∫η in A,G η ∂μ:=by
    change ∫η,(G∘T) η ∂μ.restrict E≤_
    rw [integral_congr_ae hEQ]
    change (∫η,A.indicator G (T η) ∂μ.restrict E)≤_
    rw [←integral_map hT.aemeasurable (hG.indicator hA).aestronglyMeasurable]
    rw [←integral_indicator hA]
    apply integral_mono_measure hDom
    · exact Eventually.of_forall fun η=>Set.indicator_nonneg (fun x hx=> (adjacentAnchorCost_bound F C hC x).1) _
    · exact hI.indicator hA
  exact (mul_le_mul_of_nonneg_left H hδ.le).trans (localAnchorVacancy_energy_general ρ hρ hρ1 S p hp δ hδ hControl L hL F hF C hC)
#print axioms localAnchorVacancy_pullbackEnergy_general
end
end ASEP1D
