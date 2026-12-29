import ASEPFiniteRangeCycleOutsideArrowIncrement
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeCyclePhysicalPairAt {ι:Type*} [Fintype ι] (v:ι↪Site) (e:ι≃ι)
    (b:Site) (f g:(Site→Bool)→ℂ) (η:Site→Bool):ℂ:=
  star (f η)*∑i,asepFiniteRangeAbsoluteArrowIncrement g b (v i) (v (e i)) η

def asepFiniteRangeCyclePhysicalEnergyAt {ι:Type*} [Fintype ι] (v:ι↪Site) (e:ι≃ι)
    (b:Site) (f:(Site→Bool)→ℂ) (η:Site→Bool):ℝ:=
  ∑i,‖asepFiniteRangeAbsoluteArrowIncrement f b (v i) (v (e i)) η‖^2

theorem asepFiniteRangeInsideCyclePairExact {ι:Type*} [Fintype ι] [DecidableEq ι]
    (v:ι↪Site) (e:ι≃ι) (L:Site→Fin 3) (hL:∀x,L x≠2)
    (ρ:ℝ) (f g:(Site→Bool)→ℂ):
    asepFiniteRangeFiniteComplexPair (fun a b=>asepFiniteRangeCyclePalmWeight ρ 1 a*asepFiniteRangeCycleKernel e a b)
      (asepFiniteRangeInsideCycleObservable v L f) (asepFiniteRangeInsideCycleObservable v L g)=
      ∑t:ι,∑m:({j:ι//j≠t})→Bool,(actualBernoulliProductWeight ρ m:ℂ)*
        asepFiniteRangeCyclePhysicalPairAt v e (v t) f g
          (asepFiniteRangeAbsoluteTagDecode (v t) (asepFiniteRangeCycleFill v (asepFiniteRangeCycleInsideMask t m) L)):=by
  rw [asepFiniteRangeCycleComplexPairExpansion]
  let F:=asepFiniteRangeInsideCycleObservable v L f
  let G:=asepFiniteRangeInsideCycleObservable v L g
  have H:=asepFiniteRangeCycleInsidePalmWeightedSum ρ
    (fun a=>star (F a)*∑i,if asepFiniteRangeCycleActive e i a then G (asepFiniteRangeCycleSwap e i a)-G a else 0)
  simp_rw [←mul_assoc] at H
  trans ∑t:ι,∑m:({j:ι//j≠t})→Bool,
    (actualBernoulliProductWeight ρ m:ℂ)*star (F (asepFiniteRangeCycleInsideMask t m))*
      ∑i,if asepFiniteRangeCycleActive e i (asepFiniteRangeCycleInsideMask t m) then
        G (asepFiniteRangeCycleSwap e i (asepFiniteRangeCycleInsideMask t m))-G (asepFiniteRangeCycleInsideMask t m) else 0
  · convert H using 1 <;> congr 1 <;> ext x <;> try simp
    apply Finset.sum_congr
    · ext y;simp
    · intros
      congr 3
      unfold actualBernoulliProductWeight
      apply Finset.prod_congr
      · ext y;simp
      · intros;rfl
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro m _
  unfold asepFiniteRangeCyclePhysicalPairAt F G
  rw [asepFiniteRangeInsideCycleObservableMask, mul_assoc]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have H0:=asepFiniteRangeInsideCyclePhysicalArrowIncrement v L g (asepFiniteRangeCycleInsideMask t m) e i (asepFiniteRangeCycleInsideMaskCard t m) hL
  dsimp only at H0
  rw [asepFiniteRangeCycleInsideMaskIndex] at H0
  exact H0.symm

#print axioms asepFiniteRangeInsideCyclePairExact
end
end ASEPTwoPin
