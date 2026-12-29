import ASEPActualPalmWeightedRawTagArrowField
import ASEPActualPalmMarkedCorrectedCylinderBracketMartingale
import ASEPActualPalmMarkedWeightedCorrectedCylinderBracketMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section

theorem actualPalmWeightedRawTagArrowAxis (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2):
    actualPalmWeightedRawTagArrowField ρ p (actualPalmMarkedAxisJumpWeight k)=actualPalmRawTagArrowField ρ p k:=by
  apply lp.ext;funext e
  rcases e with ⟨i,m,B⟩
  cases m <;> simp [actualPalmWeightedRawTagArrowField,actualPalmWeightedRawTagArrowCoeff,
    actualPalmRawTagArrowField,actualPalmRawTagArrowCoeff,actualPalmMarkedAxisJumpWeight]

theorem actualPalmWeightedRawTagArrowAdd (ρ:ℝ) (p:Fin 4→ℝ) (w z:Fin 4→ℝ):
    actualPalmWeightedRawTagArrowField ρ p (w+z)=actualPalmWeightedRawTagArrowField ρ p w+actualPalmWeightedRawTagArrowField ρ p z:=by
  apply lp.ext;funext e
  rw [lp.coeFn_add,Pi.add_apply]
  rcases e with ⟨i,m,B⟩
  cases m <;> simp [actualPalmWeightedRawTagArrowField,actualPalmWeightedRawTagArrowCoeff,Complex.ofReal_add]
  ring

theorem actualPalmWeightedRawTagArrowSMul (ρ:ℝ) (p:Fin 4→ℝ) (c:ℝ) (w:Fin 4→ℝ):
    actualPalmWeightedRawTagArrowField ρ p (fun i=>c*w i)=(c:ℂ) • actualPalmWeightedRawTagArrowField ρ p w:=by
  apply lp.ext;funext e
  rw [lp.coeFn_smul,Pi.smul_apply]
  rcases e with ⟨i,m,B⟩
  cases m <;> simp [actualPalmWeightedRawTagArrowField,actualPalmWeightedRawTagArrowCoeff,Complex.ofReal_mul]
  ring

theorem actualPalmMarkedWeightedRawAxis (p:Fin 4→ℝ) (k:Fin 2) (t:NNReal) (a:ActualPalmMarkedRealTimePath):
    actualPalmMarkedWeightedRawMartingale p (actualPalmMarkedAxisJumpWeight k) t a=actualPalmMarkedAxisRawMartingale p k t a:=rfl

theorem actualPalmMarkedWeightedRawAdd (p:Fin 4→ℝ) (w z:Fin 4→ℝ) (t:NNReal) (a:ActualPalmMarkedRealTimePath):
    actualPalmMarkedWeightedRawMartingale p (w+z) t a=actualPalmMarkedWeightedRawMartingale p w t a+actualPalmMarkedWeightedRawMartingale p z t a:=by
  unfold actualPalmMarkedWeightedRawMartingale
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem actualPalmMarkedWeightedRawSMul (p:Fin 4→ℝ) (c:ℝ) (w:Fin 4→ℝ) (t:NNReal) (a:ActualPalmMarkedRealTimePath):
    actualPalmMarkedWeightedRawMartingale p (fun i=>c*w i) t a=c*actualPalmMarkedWeightedRawMartingale p w t a:=by
  unfold actualPalmMarkedWeightedRawMartingale
  simp only [mul_assoc,Finset.mul_sum]

#print axioms actualPalmWeightedRawTagArrowAxis
#print axioms actualPalmWeightedRawTagArrowAdd
#print axioms actualPalmWeightedRawTagArrowSMul
#print axioms actualPalmMarkedWeightedRawAxis
#print axioms actualPalmMarkedWeightedRawAdd
#print axioms actualPalmMarkedWeightedRawSMul
end
end ASEPTwoPin
