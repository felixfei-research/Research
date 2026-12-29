import ASEPFiniteRangeMarkedMixedBracketProductCandidate
import ASEPActualPalmMarkedPastEventEqualityExtension
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedPastEventEqualityExtension (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D)) (s:NNReal)
    (f g:(ASEPFiniteRangeMarkedRealTimePath D)→ℝ) (hf:Integrable f μ) (hg:Integrable g μ)
    (H:∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),B∈asepFiniteRangeMarkedPastEvents D s→∫a in B,f a ∂μ=∫a in B,g a ∂μ):
    ∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ ((asepFiniteRangeMarkedNaturalPast D) s) B→
      (∫a in B,f a ∂μ)=∫a in B,g a ∂μ:=by
  have h0:(∫a,f a-g a ∂μ)=0:=by
    rw [integral_sub hf hg]
    exact sub_eq_zero.mpr (by simpa only [Measure.restrict_univ] using H univ (asepFiniteRangeMarkedPastEventsUniv D s))
  have hI:Integrable (fun a=>f a-g a) μ:=hf.sub hg
  intro B hB
  have he:(∫a in B,f a-g a ∂μ)=0:=by
    apply @MeasurableSpace.induction_on_inter (ASEPFiniteRangeMarkedRealTimePath D) ((asepFiniteRangeMarkedNaturalPast D) s)
      (fun B _=>(∫a in B,f a-g a ∂μ)=0)
      (asepFiniteRangeMarkedPastEvents D s) rfl (asepFiniteRangeMarkedPastEventsPiSystem D s) _ _ _ _ B hB
    · simp
    · intro B hB
      rw [integral_sub hf.integrableOn hg.integrableOn,H B hB,sub_self]
    · intro B hB H
      have hM:MeasurableSet B:=(asepFiniteRangeMarkedNaturalPastLE D) s B hB
      have E:=integral_add_compl hM hI
      rw [H,zero_add,h0] at E
      exact E
    · intro C hC hM H
      rw [integral_iUnion (fun j=>(asepFiniteRangeMarkedNaturalPastLE D) s _ (hM j)) hC hI.integrableOn]
      simp_rw [H,tsum_zero]
  rw [integral_sub hf.integrableOn hg.integrableOn] at he
  exact sub_eq_zero.mp he

#print axioms asepFiniteRangeMarkedPastEventEqualityExtension
end
end ASEPTwoPin
