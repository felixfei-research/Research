import ASEPActualPalmMarkedCountRateObservable
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmCountTotal (c:ActualPalmCountRegister):ℕ:=∑i:Fin 4,c i

theorem actualPalmMarkedArrowCountTotalLe (a:ActualPalmArrowMark) (u:ActualPalmMarkedState):
    actualPalmCountTotal (actualPalmMarkedArrowUpdate a u).2≤actualPalmCountTotal u.2+1:=by
  unfold actualPalmCountTotal
  simp_rw [actualPalmMarkedArrowCount,Finset.sum_add_distrib]
  apply Nat.add_le_add_left
  calc
    _≤∑i:Fin 4,(if a.1=i then 1 else 0):=Finset.sum_le_sum fun i _=>by
      split_ifs <;> simp_all
    _=1:=by simp [eq_comm]

def actualPalmMarkedDoubleCountTest (c:ActualPalmCountRegister) (d:ActualPalmCountRegister):ℂ:=
  if actualPalmCountTotal c+2≤actualPalmCountTotal d then 1 else 0

theorem actualPalmMarkedDoubleCountTestBound (c d:ActualPalmCountRegister):
    ‖actualPalmMarkedDoubleCountTest c d‖≤1:=by unfold actualPalmMarkedDoubleCountTest;split_ifs <;> simp

theorem actualPalmMarkedDoubleCountTestGeneratorZero (p:Fin 4→ℝ) (u:ActualPalmMarkedState):
    actualPalmMarkedCountOnlyGenerator p (actualPalmMarkedDoubleCountTest u.2) u=0:=by
  unfold actualPalmMarkedCountOnlyGenerator
  apply Finset.sum_eq_zero
  intro i _
  have h:=actualPalmMarkedArrowCountTotalLe (i,none) u
  have h':¬actualPalmCountTotal u.2+2≤actualPalmCountTotal (actualPalmMarkedArrowUpdate (i,none) u).2:=by omega
  simp [actualPalmMarkedDoubleCountTest,h']

theorem actualPalmMarkedTransitionDoubleCountBound (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (hsmall:(8*(∑i:Fin 4,p i))*t≤1/2) (u:ActualPalmMarkedState):
    actualPalmMarkedTransitionMeasure p hp t ht u {z|actualPalmCountTotal u.2+2≤actualPalmCountTotal z.2}≤
      ENNReal.ofReal (2*((8*(∑i:Fin 4,p i))*t)^2):=by
  let A:Set ActualPalmMarkedState:={z|actualPalmCountTotal u.2+2≤actualPalmCountTotal z.2}
  have hA:ActualPalmMarkedCylinderSet A:=⟨∅,fun _ _ _ _=>Iff.rfl⟩
  let F:=actualPalmMarkedDoubleCountTest u.2
  let G:=actualPalmMarkedCountSup F 1 (actualPalmMarkedDoubleCountTestBound _)
  have h0:F u.2=0:=by simp [F,actualPalmMarkedDoubleCountTest]
  have H:=actualPalmMarkedCountOnlySemigroupTaylorError p hp F 1 (actualPalmMarkedDoubleCountTestBound _) t ht hsmall u
  rw [h0,show actualPalmMarkedCountOnlyGenerator p F u=0 from actualPalmMarkedDoubleCountTestGeneratorZero p u,mul_zero,sub_zero,sub_zero] at H
  have he:G=actualPalmMarkedSetIndicator A hA:=by
    apply Subtype.ext;apply lp.ext;funext z
    rw [actualPalmMarkedSetIndicatorApply]
    change F z.2=_
    unfold F actualPalmMarkedDoubleCountTest A
    by_cases h:actualPalmCountTotal u.2+2≤actualPalmCountTotal z.2 <;> simp [h]
  change ‖(actualPalmMarkedInfiniteSupSemigroup p hp t ht G).1 u‖≤_ at H
  rw [he] at H
  rw [actualPalmMarkedTransitionCylinder p hp t ht u A hA]
  apply ENNReal.ofReal_le_ofReal
  exact (Complex.re_le_norm _).trans (by simpa using H)

#print axioms actualPalmMarkedArrowCountTotalLe
#print axioms actualPalmMarkedDoubleCountTestBound
#print axioms actualPalmMarkedDoubleCountTestGeneratorZero
#print axioms actualPalmMarkedTransitionDoubleCountBound
end
end ASEPTwoPin
