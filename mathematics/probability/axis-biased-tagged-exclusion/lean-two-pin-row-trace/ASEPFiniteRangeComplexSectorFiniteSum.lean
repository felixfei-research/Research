import ASEPFiniteRangeComplexFiniteSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeComplexSectorFiniteSum {ι:Type*} (S:Finset ι)
    (A:ι→ℂ) (E F:ι→ℝ) (C:ℝ) (hC:0≤C)
    (hE:∀i∈S,0≤E i) (hF:∀i∈S,0≤F i)
    (h:∀i∈S,‖A i‖≤C*Real.sqrt (E i)*Real.sqrt (F i)):
    ‖∑i∈S,A i‖≤C*Real.sqrt (∑i∈S,E i)*Real.sqrt (∑i∈S,F i):=by
  have H:=Real.sum_mul_le_sqrt_mul_sqrt S (fun i=>Real.sqrt (E i)) (fun i=>Real.sqrt (F i))
  have e:(∑i∈S,Real.sqrt (E i)^2)=∑i∈S,E i:=Finset.sum_congr rfl (fun i hi=>Real.sq_sqrt (hE i hi))
  have f:(∑i∈S,Real.sqrt (F i)^2)=∑i∈S,F i:=Finset.sum_congr rfl (fun i hi=>Real.sq_sqrt (hF i hi))
  rw [e,f] at H
  calc
    _≤∑i∈S,‖A i‖:=norm_sum_le _ _
    _≤∑i∈S,C*Real.sqrt (E i)*Real.sqrt (F i):=Finset.sum_le_sum h
    _=C*(∑i∈S,Real.sqrt (E i)*Real.sqrt (F i)):=by simp_rw [mul_assoc,Finset.mul_sum]
    _≤_:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left H hC

theorem asepFiniteRangeComplexCycleSectorConditionalSum {ι κ:Type*} [Fintype ι] [DecidableEq ι]
    (e:ι≃ι):
    ∃C:ℝ,0≤C∧∀(S:Finset κ) (w:κ→ASEPFiniteRangeCycleState ι→ℝ)
    (hw:∀k a,0≤w k a) (hInv:∀k a i,w k (asepFiniteRangeCycleSwap e i a)=w k a)
    (f g:κ→ASEPFiniteRangeCycleState ι→ℂ),
    ‖∑k∈S,asepFiniteRangeFiniteComplexPair (fun a b=>w k a*asepFiniteRangeCycleKernel e a b) (f k) (g k)‖≤
      C*Real.sqrt (∑k∈S,asepFiniteRangeFiniteComplexEnergy (fun a b=>w k a*asepFiniteRangeCycleKernel e a b) (f k))*
        Real.sqrt (∑k∈S,asepFiniteRangeFiniteComplexEnergy (fun a b=>w k a*asepFiniteRangeCycleKernel e a b) (g k)):=by
  obtain ⟨C,hC,H⟩:=asepFiniteRangeTaggedCycleComplexUniformWeightedSector e
  refine ⟨C,hC,fun S w hw hInv f g=>?_⟩
  apply asepFiniteRangeComplexSectorFiniteSum _ _ _ _ _ hC
  · intro k _
    unfold asepFiniteRangeFiniteComplexEnergy
    exact Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun b _=>mul_nonneg (mul_nonneg (hw k a) (asepFiniteRangeCycleKernelNonneg e a b)) (sq_nonneg _)))
  · intro k _
    unfold asepFiniteRangeFiniteComplexEnergy
    exact Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun b _=>mul_nonneg (mul_nonneg (hw k a) (asepFiniteRangeCycleKernelNonneg e a b)) (sq_nonneg _)))
  · intro k _
    exact H (w k) (hw k) (hInv k) (f k) (g k)

#print axioms asepFiniteRangeComplexSectorFiniteSum
#print axioms asepFiniteRangeComplexCycleSectorConditionalSum
end
end ASEPTwoPin
