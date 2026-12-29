import ASEPFiniteRangeMarkedJointTimeMeasurable
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedCountOnlyGenerator (D:Finset Site) (p:Site→ℝ) (F:ASEPFiniteRangeCountRegister D→ℂ) (u:ASEPFiniteRangeMarkedState D):ℂ:=
  ∑i∈D,(p i:ℂ)*(F (asepFiniteRangeMarkedArrowUpdate D (i,none) u).2-F u.2)

theorem asepFiniteRangeMarkedCountOnlyFiniteGenerator (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site)
    (F:ASEPFiniteRangeCountRegister D→ℂ) (u:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeMarkedLocalGeneratorLinear D p S (fun z=>F z.2) u=asepFiniteRangeMarkedCountOnlyGenerator D p F u:=by
  change asepFiniteRangeMarkedLocalGenerator D p S (fun z=>F z.2) u=_
  unfold asepFiniteRangeMarkedLocalGenerator asepFiniteRangeMarkedArrowSum asepFiniteRangeFiniteArrowRate asepFiniteRangeMarkedCountOnlyGenerator
  simp_rw [asepFiniteRangeMarkedBulkCountUnchanged,Finset.sum_const,nsmul_eq_mul,Complex.ofReal_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

def asepFiniteRangeMarkedCountTrunc (D:Finset Site) (i:{z:Site // z∈D}) (m:ℕ) (c:ASEPFiniteRangeCountRegister D):ℂ:=
  (min (c i) m:ℕ)

theorem asepFiniteRangeMarkedCountTruncBound (D:Finset Site) (i:{z:Site // z∈D}) (m:ℕ) (c:ASEPFiniteRangeCountRegister D):
    ‖asepFiniteRangeMarkedCountTrunc D i m c‖≤m:=by
  unfold asepFiniteRangeMarkedCountTrunc
  rw [Complex.norm_natCast]
  exact_mod_cast min_le_right (c i) m

theorem asepFiniteRangeMarkedCountTruncGenerator (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (m:ℕ) (u:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeMarkedCountOnlyGenerator D p (asepFiniteRangeMarkedCountTrunc D i m) u=
      if u.2 i<m∧asepFiniteRangeArrowGate (i.val,none) u.1=true then (p i.val:ℂ) else 0:=by
  unfold asepFiniteRangeMarkedCountOnlyGenerator asepFiniteRangeMarkedCountTrunc
  rw [Finset.sum_eq_single i.val]
  · rw [asepFiniteRangeMarkedArrowCount]
    by_cases hm:u.2 i<m <;> by_cases hG:asepFiniteRangeArrowGate (i.val,none) u.1=true
    · have hle:u.2 i+1≤m:=by omega
      simp [hm,hG,min_eq_left hm.le,min_eq_left hle]
    · simp [hm,hG]
    · have hle:m≤u.2 i:=by omega
      have hle':m≤u.2 i+1:=by omega
      simp [hm,hG,min_eq_right hle,min_eq_right hle']
    · simp [hm,hG]
  · intro j hj hji
    rw [asepFiniteRangeMarkedArrowCount]
    simp [hji]
  · exact fun hi=>False.elim (hi i.property)

#print axioms asepFiniteRangeMarkedCountOnlyFiniteGenerator
#print axioms asepFiniteRangeMarkedCountTruncBound
#print axioms asepFiniteRangeMarkedCountTruncGenerator
end
end ASEPTwoPin
