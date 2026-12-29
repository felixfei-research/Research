import ASEPFiniteRangeCyclePhysicalPairEnergy
import ASEPFiniteRangeCycleRealWeightedSums
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeInsideCycleEnergyExact {ι:Type*} [Fintype ι]
    (v:ι↪Site) (e:ι≃ι) (L:Site→Fin 3) (hL:∀x,L x≠2)
    (ρ:ℝ) (f:(Site→Bool)→ℂ):
    asepFiniteRangeFiniteComplexEnergy (fun a b=>asepFiniteRangeCyclePalmWeight ρ 1 a*asepFiniteRangeCycleKernel e a b)
      (asepFiniteRangeInsideCycleObservable v L f)=
      ∑t:ι,∑m:({j:ι//j≠t})→Bool,actualBernoulliProductWeight ρ m*
        asepFiniteRangeCyclePhysicalEnergyAt v e (v t) f
          (asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeCycleFill v (asepFiniteRangeCycleInsideMask t m) L)):=by
  rw [asepFiniteRangeCycleComplexEnergyExpansion]
  let F:=asepFiniteRangeInsideCycleObservable v L f
  have H:=asepFiniteRangeCycleInsidePalmRealWeightedSum ρ
    (fun a=>∑i,if asepFiniteRangeCycleActive e i a then ‖F (asepFiniteRangeCycleSwap e i a)-F a‖^2 else 0)
  rw [H]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  unfold asepFiniteRangeCyclePhysicalEnergyAt F
  apply Finset.sum_congr rfl
  intro i _
  have H0:=asepFiniteRangeInsideCyclePhysicalArrowIncrement v L f (asepFiniteRangeCycleInsideMask t m) e i (asepFiniteRangeCycleInsideMaskCard t m) hL
  dsimp only at H0
  rw [asepFiniteRangeCycleInsideMaskIndex] at H0
  rw [H0]
  split_ifs <;> simp

#print axioms asepFiniteRangeInsideCycleEnergyExact
end
end ASEPTwoPin
