import ASEPFiniteRangeCycleInsideEnergyExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeOutsideCyclePairExact {ι:Type*} [Fintype ι]
    (v:ι↪Site) (e:ι≃ι) (L:Site→Fin 3) (b:Site) (hb:¬∃i,v i=b) (hL:∀x,L x=2↔x=b)
    (ρ:ℝ) (f g:(Site→Bool)→ℂ):
    asepFiniteRangeFiniteComplexPair (fun a c=>asepFiniteRangeCyclePalmWeight ρ 0 a*asepFiniteRangeCycleKernel e a c)
      (asepFiniteRangeOutsideCycleObservable v L b f) (asepFiniteRangeOutsideCycleObservable v L b g)=
      ∑m:ι→Bool,(actualBernoulliProductWeight ρ m:ℂ)*
        asepFiniteRangeCyclePhysicalPairAt v e b f g
          (asepFiniteRangeAbsoluteTagDecode b (asepFiniteRangeCycleFill v (asepFiniteRangeCycleOutsideMask m) L)):=by
  rw [asepFiniteRangeCycleComplexPairExpansion]
  let F:=asepFiniteRangeOutsideCycleObservable v L b f
  let G:=asepFiniteRangeOutsideCycleObservable v L b g
  have H:=asepFiniteRangeCycleOutsidePalmWeightedSum ρ
    (fun a=>star (F a)*∑i,if asepFiniteRangeCycleActive e i a then G (asepFiniteRangeCycleSwap e i a)-G a else 0)
  simp_rw [←mul_assoc] at H
  rw [H]
  apply Finset.sum_congr rfl
  intro m _
  unfold asepFiniteRangeCyclePhysicalPairAt F G asepFiniteRangeOutsideCycleObservable
  rw [mul_assoc]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (asepFiniteRangeOutsideCyclePhysicalArrowIncrement v L b g _ e i (asepFiniteRangeCycleOutsideMaskNoTag m) hb hL).symm

theorem asepFiniteRangeOutsideCycleEnergyExact {ι:Type*} [Fintype ι]
    (v:ι↪Site) (e:ι≃ι) (L:Site→Fin 3) (b:Site) (hb:¬∃i,v i=b) (hL:∀x,L x=2↔x=b)
    (ρ:ℝ) (f:(Site→Bool)→ℂ):
    asepFiniteRangeFiniteComplexEnergy (fun a c=>asepFiniteRangeCyclePalmWeight ρ 0 a*asepFiniteRangeCycleKernel e a c)
      (asepFiniteRangeOutsideCycleObservable v L b f)=
      ∑m:ι→Bool,actualBernoulliProductWeight ρ m*
        asepFiniteRangeCyclePhysicalEnergyAt v e b f
          (asepFiniteRangeAbsoluteTagDecode b (asepFiniteRangeCycleFill v (asepFiniteRangeCycleOutsideMask m) L)):=by
  rw [asepFiniteRangeCycleComplexEnergyExpansion]
  let F:=asepFiniteRangeOutsideCycleObservable v L b f
  have H:=asepFiniteRangeCycleOutsidePalmRealWeightedSum ρ
    (fun a=>∑i,if asepFiniteRangeCycleActive e i a then ‖F (asepFiniteRangeCycleSwap e i a)-F a‖^2 else 0)
  rw [H]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  unfold asepFiniteRangeCyclePhysicalEnergyAt F
  apply Finset.sum_congr rfl
  intro i _
  have H0:=asepFiniteRangeOutsideCyclePhysicalArrowIncrement v L b f _ e i (asepFiniteRangeCycleOutsideMaskNoTag m) hb hL
  dsimp only at H0
  rw [H0]
  split_ifs <;> simp

#print axioms asepFiniteRangeOutsideCyclePairExact
#print axioms asepFiniteRangeOutsideCycleEnergyExact
end
end ASEPTwoPin
