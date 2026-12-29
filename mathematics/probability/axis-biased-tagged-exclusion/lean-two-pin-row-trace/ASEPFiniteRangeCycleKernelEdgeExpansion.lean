import ASEPFiniteRangeCycleOutsidePalmWeightedSum
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeCycleKernelComplexEdgeSum {ι:Type*} [Fintype ι] [DecidableEq ι]
    (e:ι≃ι) (a:ASEPFiniteRangeCycleState ι) (H:ASEPFiniteRangeCycleState ι→ℂ):
    (∑b,(asepFiniteRangeCycleKernel e a b:ℂ)*H b)=
      ∑i,if asepFiniteRangeCycleActive e i a then H (asepFiniteRangeCycleSwap e i a) else 0:=by
  unfold asepFiniteRangeCycleKernel
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:asepFiniteRangeCycleActive e i a
  · rw [if_pos h]
    rw [Finset.sum_eq_single (asepFiniteRangeCycleSwap e i a)]
    · simp [h]
    · intro b _ hn;simp [h,Ne.symm hn]
    · simp
  · simp [h]

theorem asepFiniteRangeCycleComplexPairExpansion {ι:Type*} [Fintype ι] [DecidableEq ι]
    (e:ι≃ι) (w:ASEPFiniteRangeCycleState ι→ℝ) (f g:ASEPFiniteRangeCycleState ι→ℂ):
    asepFiniteRangeFiniteComplexPair (fun a b=>w a*asepFiniteRangeCycleKernel e a b) f g=
      ∑a,(w a:ℂ)*star (f a)*∑i,if asepFiniteRangeCycleActive e i a then g (asepFiniteRangeCycleSwap e i a)-g a else 0:=by
  unfold asepFiniteRangeFiniteComplexPair
  apply Finset.sum_congr rfl
  intro a _
  push_cast
  rw [←asepFiniteRangeCycleKernelComplexEdgeSum e a (fun b=>g b-g a),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem asepFiniteRangeCycleComplexEnergyExpansion {ι:Type*} [Fintype ι] [DecidableEq ι]
    (e:ι≃ι) (w:ASEPFiniteRangeCycleState ι→ℝ) (f:ASEPFiniteRangeCycleState ι→ℂ):
    asepFiniteRangeFiniteComplexEnergy (fun a b=>w a*asepFiniteRangeCycleKernel e a b) f=
      ∑a,w a*∑i,if asepFiniteRangeCycleActive e i a then ‖f (asepFiniteRangeCycleSwap e i a)-f a‖^2 else 0:=by
  unfold asepFiniteRangeFiniteComplexEnergy
  apply Finset.sum_congr rfl
  intro a _
  unfold asepFiniteRangeCycleKernel
  simp_rw [mul_assoc,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:asepFiniteRangeCycleActive e i a
  · simp [h,Finset.sum_ite_eq']
  · simp [h]

#print axioms asepFiniteRangeCycleKernelComplexEdgeSum
#print axioms asepFiniteRangeCycleComplexPairExpansion
#print axioms asepFiniteRangeCycleComplexEnergyExpansion
end
end ASEPTwoPin
