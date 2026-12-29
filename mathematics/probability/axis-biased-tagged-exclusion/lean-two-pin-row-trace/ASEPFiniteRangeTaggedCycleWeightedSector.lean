import ASEPFiniteRangeTaggedCycleBalance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeCycleSwapLabelMass {ι:Type*} [Fintype ι] [DecidableEq ι] (e:ι≃ι) (i:ι)
    (a:ASEPFiniteRangeCycleState ι) (φ:Fin 3→ℝ):
    (∑j,φ (asepFiniteRangeCycleSwap e i a j))=∑j,φ (a j):=
  Equiv.sum_comp (Equiv.swap i (e i)) (fun j=>φ (a j))

theorem asepFiniteRangeCycleKernelWeightInvariant {ι:Type*} [Fintype ι] [DecidableEq ι] (e:ι≃ι)
    (w:ASEPFiniteRangeCycleState ι→ℝ)
    (hw:∀a i,w (asepFiniteRangeCycleSwap e i a)=w a) (a b:ASEPFiniteRangeCycleState ι):
    w a*asepFiniteRangeCycleKernel e a b=w b*asepFiniteRangeCycleKernel e a b:=by
  unfold asepFiniteRangeCycleKernel
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · rw [←h.2,hw]
  · ring

theorem asepFiniteRangeCycleWeightedBalance {ι:Type*} [Fintype ι] [DecidableEq ι] (e:ι≃ι)
    (w:ASEPFiniteRangeCycleState ι→ℝ) (hw:∀a i,w (asepFiniteRangeCycleSwap e i a)=w a)
    (a:ASEPFiniteRangeCycleState ι):
    (∑b,w a*asepFiniteRangeCycleKernel e a b)=∑b,w b*asepFiniteRangeCycleKernel e b a:=by
  rw [←Finset.mul_sum,asepFiniteRangeCycleKernelBalance e a,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _=>(asepFiniteRangeCycleKernelWeightInvariant e w hw b a).symm

theorem asepFiniteRangeCycleWeightedSector {ι:Type*} [Fintype ι] [DecidableEq ι] (e:ι≃ι)
    (w:ASEPFiniteRangeCycleState ι→ℝ) (hw0:∀a,0≤w a) (hw:∀a i,w (asepFiniteRangeCycleSwap e i a)=w a):
    let q:=fun a b=>w a*asepFiniteRangeCycleKernel e a b
    ∃C:ℝ,0≤C∧∀f g,|∑i,∑j,q i j*f i*(g j-g i)|≤
      C*Real.sqrt (asepFiniteRangeFiniteBalancedEnergy q f)*Real.sqrt (asepFiniteRangeFiniteBalancedEnergy q g):=
  asepFiniteRangeFiniteBalancedEnergySector _ (fun a b=>mul_nonneg (hw0 a) (asepFiniteRangeCycleKernelNonneg e a b))
    (asepFiniteRangeCycleWeightedBalance e w hw)

#print axioms asepFiniteRangeCycleSwapLabelMass
#print axioms asepFiniteRangeCycleWeightedBalance
#print axioms asepFiniteRangeCycleWeightedSector
end
end ASEPTwoPin
