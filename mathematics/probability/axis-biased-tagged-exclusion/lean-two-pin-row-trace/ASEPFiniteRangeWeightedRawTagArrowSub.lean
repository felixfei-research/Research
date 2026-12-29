import ASEPFiniteRangeWeightedRawTagArrowLinear
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section

theorem asepFiniteRangeWeightedRawTagArrowSub (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (w z:{z:Site // z∈D}→ℝ):
    asepFiniteRangeWeightedRawTagArrowField ρ D p (w-z)=asepFiniteRangeWeightedRawTagArrowField ρ D p w-asepFiniteRangeWeightedRawTagArrowField ρ D p z:=by
  apply lp.ext;funext e
  rw [lp.coeFn_sub,Pi.sub_apply]
  rcases e with ⟨i,m,B⟩
  cases m <;> simp [asepFiniteRangeWeightedRawTagArrowField,asepFiniteRangeWeightedRawTagArrowCoeff,Complex.ofReal_sub]
  ring

theorem asepFiniteRangeMarkedWeightedRawSub (D:Finset Site) (p:Site→ℝ) (w z:{z:Site // z∈D}→ℝ) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    asepFiniteRangeMarkedWeightedRawMartingale D p (w-z) t a=asepFiniteRangeMarkedWeightedRawMartingale D p w t a-asepFiniteRangeMarkedWeightedRawMartingale D p z t a:=by
  unfold asepFiniteRangeMarkedWeightedRawMartingale
  simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

#print axioms asepFiniteRangeWeightedRawTagArrowSub
#print axioms asepFiniteRangeMarkedWeightedRawSub
end
end ASEPTwoPin
