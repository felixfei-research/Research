import ASEPActualPalmWeightedRawTagArrowLinear
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section

theorem actualPalmWeightedRawTagArrowSub (ρ:ℝ) (p:Fin 4→ℝ) (w z:Fin 4→ℝ):
    actualPalmWeightedRawTagArrowField ρ p (w-z)=actualPalmWeightedRawTagArrowField ρ p w-actualPalmWeightedRawTagArrowField ρ p z:=by
  apply lp.ext;funext e
  rw [lp.coeFn_sub,Pi.sub_apply]
  rcases e with ⟨i,m,B⟩
  cases m <;> simp [actualPalmWeightedRawTagArrowField,actualPalmWeightedRawTagArrowCoeff,Complex.ofReal_sub]
  ring

theorem actualPalmMarkedWeightedRawSub (p:Fin 4→ℝ) (w z:Fin 4→ℝ) (t:NNReal) (a:ActualPalmMarkedRealTimePath):
    actualPalmMarkedWeightedRawMartingale p (w-z) t a=actualPalmMarkedWeightedRawMartingale p w t a-actualPalmMarkedWeightedRawMartingale p z t a:=by
  unfold actualPalmMarkedWeightedRawMartingale
  simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

#print axioms actualPalmWeightedRawTagArrowSub
#print axioms actualPalmMarkedWeightedRawSub
end
end ASEPTwoPin
