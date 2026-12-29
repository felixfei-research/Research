import ASEPFiniteRangeWeightedRawTagArrowField
import ASEPFiniteRangeMarkedCorrectedCylinderBracketMartingale
import ASEPFiniteRangeMarkedWeightedCorrectedCylinderBracketMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section

theorem asepFiniteRangeWeightedRawTagArrowAxis (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (k:Fin 2):
    asepFiniteRangeWeightedRawTagArrowField ρ D p (asepFiniteRangeMarkedAxisJumpWeight D k)=asepFiniteRangeRawTagArrowField ρ D p k:=by
  apply lp.ext;funext e
  rcases e with ⟨i,m,B⟩
  cases m <;> simp [asepFiniteRangeWeightedRawTagArrowField,asepFiniteRangeWeightedRawTagArrowCoeff,
    asepFiniteRangeRawTagArrowField,asepFiniteRangeRawTagArrowCoeff,asepFiniteRangeMarkedAxisJumpWeight]

theorem asepFiniteRangeWeightedRawTagArrowAdd (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (w z:{z:Site // z∈D}→ℝ):
    asepFiniteRangeWeightedRawTagArrowField ρ D p (w+z)=asepFiniteRangeWeightedRawTagArrowField ρ D p w+asepFiniteRangeWeightedRawTagArrowField ρ D p z:=by
  apply lp.ext;funext e
  rw [lp.coeFn_add,Pi.add_apply]
  rcases e with ⟨i,m,B⟩
  cases m <;> simp [asepFiniteRangeWeightedRawTagArrowField,asepFiniteRangeWeightedRawTagArrowCoeff,Complex.ofReal_add]
  ring

theorem asepFiniteRangeWeightedRawTagArrowSMul (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (c:ℝ) (w:{z:Site // z∈D}→ℝ):
    asepFiniteRangeWeightedRawTagArrowField ρ D p (fun i=>c*w i)=(c:ℂ) • asepFiniteRangeWeightedRawTagArrowField ρ D p w:=by
  apply lp.ext;funext e
  rw [lp.coeFn_smul,Pi.smul_apply]
  rcases e with ⟨i,m,B⟩
  cases m <;> simp [asepFiniteRangeWeightedRawTagArrowField,asepFiniteRangeWeightedRawTagArrowCoeff,Complex.ofReal_mul]
  ring

theorem asepFiniteRangeMarkedWeightedRawAxis (D:Finset Site) (p:Site→ℝ) (k:Fin 2) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    asepFiniteRangeMarkedWeightedRawMartingale D p (asepFiniteRangeMarkedAxisJumpWeight D k) t a=asepFiniteRangeMarkedAxisRawMartingale D p k t a:=rfl

theorem asepFiniteRangeMarkedWeightedRawAdd (D:Finset Site) (p:Site→ℝ) (w z:{z:Site // z∈D}→ℝ) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    asepFiniteRangeMarkedWeightedRawMartingale D p (w+z) t a=asepFiniteRangeMarkedWeightedRawMartingale D p w t a+asepFiniteRangeMarkedWeightedRawMartingale D p z t a:=by
  unfold asepFiniteRangeMarkedWeightedRawMartingale
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem asepFiniteRangeMarkedWeightedRawSMul (D:Finset Site) (p:Site→ℝ) (c:ℝ) (w:{z:Site // z∈D}→ℝ) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    asepFiniteRangeMarkedWeightedRawMartingale D p (fun i=>c*w i) t a=c*asepFiniteRangeMarkedWeightedRawMartingale D p w t a:=by
  unfold asepFiniteRangeMarkedWeightedRawMartingale
  simp only [mul_assoc,Finset.mul_sum]

#print axioms asepFiniteRangeWeightedRawTagArrowAxis
#print axioms asepFiniteRangeWeightedRawTagArrowAdd
#print axioms asepFiniteRangeWeightedRawTagArrowSMul
#print axioms asepFiniteRangeMarkedWeightedRawAxis
#print axioms asepFiniteRangeMarkedWeightedRawAdd
#print axioms asepFiniteRangeMarkedWeightedRawSMul
end
end ASEPTwoPin
