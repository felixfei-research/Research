import ASEP1DCentralGapExitDrift
import ASEP1DRankResolventShiftUniform
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
def anchorReadySet (K:ℕ):Set (ℤ→Bool):={η|centralGapClipped K η<(K:ℝ)∧∃v:ℤ,v∈Finset.Icc (-(K:ℤ)) (K:ℤ)∧palmOccupation η v=false}
theorem anchorReadySet_measurable (K:ℕ):MeasurableSet (anchorReadySet K):=by
  unfold anchorReadySet
  have H:{η:ℤ→Bool|∃v:ℤ,v∈Finset.Icc (-(K:ℤ)) (K:ℤ)∧palmOccupation η v=false}=
      ⋃v:ℤ,if v∈Finset.Icc (-(K:ℤ)) (K:ℤ) then (fun η=>palmOccupation η v) ⁻¹' {false} else ∅:=by
    ext η
    simp only [Set.mem_setOf_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨v,hv,h⟩;refine ⟨v,?_⟩;rw [if_pos hv];exact h
    · rintro ⟨v,h⟩;split_ifs at h with hv;exact ⟨v,hv,h⟩;exact False.elim h
  change MeasurableSet ({η|centralGapClipped K η<(K:ℝ)}∩{η|∃v:ℤ,v∈Finset.Icc (-(K:ℤ)) (K:ℤ)∧palmOccupation η v=false})
  rw [H]
  apply MeasurableSet.inter ((centralGapClipped_measurable K) measurableSet_Iio)
  apply MeasurableSet.iUnion
  intro v;split_ifs
  · exact (palmOccupation_eval_measurable v) (measurableSet_singleton false)
  · exact MeasurableSet.empty
theorem anchorReadySet_exact (K:ℕ) (η:ℤ→Bool) (hη:labTwoSided η):η∈anchorReadySet K↔η∈anchorVacancySet (K:ℤ):=by
  unfold anchorReadySet anchorVacancySet
  simp only [Set.mem_setOf_eq,Finset.mem_Icc,←abs_le,hη,true_and]
  have hb:orderPosition η 1=(gapSequence η 0:ℤ)+1:=by have H:=orderPosition_step η 0;simpa [orderPosition_zero] using H
  rw [hb,centralGapClipped_exact K η hη]
  constructor
  · rintro ⟨h,hv⟩
    refine ⟨?_,hv⟩
    have h':min K (gapSequence η 0)<K:=by exact_mod_cast h
    omega
  · rintro ⟨h,hv⟩
    have h':min K (gapSequence η 0)<K:=by omega
    exact ⟨by exact_mod_cast h',hv⟩
def anchorReadyIndicator (K:ℕ):(ℤ→Bool)→ℝ:=(anchorReadySet K).indicator (fun _=>1)
theorem anchorReadyIndicator_support (K:ℕ):orderPhysicalSupport (K:ℤ) (anchorReadyIndicator K):=by
  intro η ξ h
  have he:η∈anchorReadySet K↔ξ∈anchorReadySet K:=by
    unfold anchorReadySet
    simp only [Set.mem_setOf_eq,Finset.mem_Icc,←abs_le]
    rw [centralGapClipped_support K η ξ h]
    constructor <;> rintro ⟨h1,v,hv,hv'⟩
    · exact ⟨h1,v,hv,(h v hv).symm.trans hv'⟩
    · exact ⟨h1,v,hv,(h v hv).trans hv'⟩
  unfold anchorReadyIndicator
  by_cases h1:η∈anchorReadySet K
  · simp [h1,he.mp h1]
  · have h2:ξ∉anchorReadySet K:=fun H=>h1 (he.mpr H)
    simp [h1,h2]
theorem anchorReadyIndicator_measurable (K:ℕ):Measurable (anchorReadyIndicator K):=measurable_const.indicator (anchorReadySet_measurable K)
theorem anchorReadyIndicator_bound (K:ℕ) (η:ℤ→Bool):|anchorReadyIndicator K η|≤1:=by
  unfold anchorReadyIndicator
  by_cases h:η∈anchorReadySet K <;> simp [h]
theorem anchorReady_of_positiveGap (K:ℕ) (η:ℤ→Bool) (hη:labTwoSided η) (h0:0<gapSequence η 0) (hK:gapSequence η 0<K):
    η∈anchorReadySet K:=by
  apply (anchorReadySet_exact K η hη).mpr
  have hb:orderPosition η 1=(gapSequence η 0:ℤ)+1:=by have H:=orderPosition_step η 0;simpa [orderPosition_zero] using H
  have hv:=centralGap_arrow_large_vacancy η hη 1 (by norm_num) (by omega)
  exact ⟨hη,by omega,1,by rw [abs_one];omega,hv⟩
#print axioms anchorReadySet_measurable
#print axioms anchorReadySet_exact
#print axioms anchorReadyIndicator_support
#print axioms anchorReadyIndicator_measurable
#print axioms anchorReadyIndicator_bound
#print axioms anchorReady_of_positiveGap
end
end ASEP1D
