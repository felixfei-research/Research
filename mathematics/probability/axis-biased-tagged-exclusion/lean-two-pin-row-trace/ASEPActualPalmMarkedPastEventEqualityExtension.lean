import ASEPActualPalmMarkedMixedBracketProductCandidate
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedPastEventEqualityExtension (μ:Measure ActualPalmMarkedRealTimePath) (s:NNReal)
    (f g:ActualPalmMarkedRealTimePath→ℝ) (hf:Integrable f μ) (hg:Integrable g μ)
    (H:∀B:Set ActualPalmMarkedRealTimePath,B∈actualPalmMarkedPastEvents s→∫a in B,f a ∂μ=∫a in B,g a ∂μ):
    ∀B:Set ActualPalmMarkedRealTimePath,@MeasurableSet _ (actualPalmMarkedNaturalPast s) B→
      (∫a in B,f a ∂μ)=∫a in B,g a ∂μ:=by
  have h0:(∫a,f a-g a ∂μ)=0:=by
    rw [integral_sub hf hg]
    exact sub_eq_zero.mpr (by simpa only [Measure.restrict_univ] using H univ (actualPalmMarkedPastEventsUniv s))
  have hI:Integrable (fun a=>f a-g a) μ:=hf.sub hg
  intro B hB
  have he:(∫a in B,f a-g a ∂μ)=0:=by
    apply @MeasurableSpace.induction_on_inter ActualPalmMarkedRealTimePath (actualPalmMarkedNaturalPast s)
      (fun B _=>(∫a in B,f a-g a ∂μ)=0)
      (actualPalmMarkedPastEvents s) rfl (actualPalmMarkedPastEventsPiSystem s) _ _ _ _ B hB
    · simp
    · intro B hB
      rw [integral_sub hf.integrableOn hg.integrableOn,H B hB,sub_self]
    · intro B hB H
      have hM:MeasurableSet B:=actualPalmMarkedNaturalPastLE s B hB
      have E:=integral_add_compl hM hI
      rw [H,zero_add,h0] at E
      exact E
    · intro C hC hM H
      rw [integral_iUnion (fun j=>actualPalmMarkedNaturalPastLE s _ (hM j)) hC hI.integrableOn]
      simp_rw [H,tsum_zero]
  rw [integral_sub hf.integrableOn hg.integrableOn] at he
  exact sub_eq_zero.mp he

#print axioms actualPalmMarkedPastEventEqualityExtension
end
end ASEPTwoPin
