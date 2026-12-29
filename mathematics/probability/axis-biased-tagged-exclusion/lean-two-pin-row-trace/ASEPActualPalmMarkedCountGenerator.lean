import ASEPActualPalmMarkedJointCadlag
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedCountOnlyGenerator (p:Fin 4→ℝ) (F:ActualPalmCountRegister→ℂ) (u:ActualPalmMarkedState):ℂ:=
  ∑i:Fin 4,(p i:ℂ)*(F (actualPalmMarkedArrowUpdate (i,none) u).2-F u.2)

theorem actualPalmMarkedCountOnlyFiniteGenerator (p:Fin 4→ℝ) (S:Fin 4→Finset Site)
    (F:ActualPalmCountRegister→ℂ) (u:ActualPalmMarkedState):
    actualPalmMarkedGeneratorLinear p S (fun z=>F z.2) u=actualPalmMarkedCountOnlyGenerator p F u:=by
  change actualPalmMarkedFiniteGenerator p S (fun z=>F z.2) u=_
  unfold actualPalmMarkedFiniteGenerator actualPalmMarkedArrowSum actualPalmFiniteArrowRate actualPalmMarkedCountOnlyGenerator
  simp_rw [actualPalmMarkedBulkCountUnchanged,Finset.sum_const,nsmul_eq_mul,Complex.ofReal_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

def actualPalmMarkedCountTrunc (i:Fin 4) (m:ℕ) (c:ActualPalmCountRegister):ℂ:=
  (min (c i) m:ℕ)

theorem actualPalmMarkedCountTruncBound (i:Fin 4) (m:ℕ) (c:ActualPalmCountRegister):
    ‖actualPalmMarkedCountTrunc i m c‖≤m:=by
  unfold actualPalmMarkedCountTrunc
  rw [Complex.norm_natCast]
  exact_mod_cast min_le_right (c i) m

theorem actualPalmMarkedCountTruncGenerator (p:Fin 4→ℝ) (i:Fin 4) (m:ℕ) (u:ActualPalmMarkedState):
    actualPalmMarkedCountOnlyGenerator p (actualPalmMarkedCountTrunc i m) u=
      if u.2 i<m∧actualPalmArrowGate (i,none) u.1=true then (p i:ℂ) else 0:=by
  unfold actualPalmMarkedCountOnlyGenerator actualPalmMarkedCountTrunc
  rw [Finset.sum_eq_single i]
  · rw [actualPalmMarkedArrowCount]
    by_cases hm:u.2 i<m <;> by_cases hG:actualPalmArrowGate (i,none) u.1=true
    · have hle:u.2 i+1≤m:=by omega
      simp [hm,hG,min_eq_left hm.le,min_eq_left hle]
    · simp [hm,hG]
    · have hle:m≤u.2 i:=by omega
      have hle':m≤u.2 i+1:=by omega
      simp [hm,hG,min_eq_right hle,min_eq_right hle']
    · simp [hm,hG]
  · intro j hj hji
    rw [actualPalmMarkedArrowCount]
    simp [hji]
  · simp

#print axioms actualPalmMarkedCountOnlyFiniteGenerator
#print axioms actualPalmMarkedCountTruncBound
#print axioms actualPalmMarkedCountTruncGenerator
end
end ASEPTwoPin
