import ASEP1DTaggedVacancyLoopLeftEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
def gapVacancyWeight (g:ℤ→ℕ):ℝ:=if g 0=0 then (if 0<g (-1) then 1 else 0)+(if 0<g 1 then 1 else 0) else 0
theorem gapZero_iff_nextOccupied (η:ℤ→Bool) (hη:labTwoSided η):
    gapSequence η 0=0↔palmOccupation η 1=true:=by
  have H:=orderPosition_step η 0
  rw [orderPosition_zero,show (0:ℤ)+1=1 by norm_num,sub_zero] at H
  constructor
  · intro h
    have H1:orderPosition η 1=1:=by omega
    rw [←H1]
    exact orderPosition_occupied η hη.1 hη.2 1
  · intro h
    have E:=orderPosition_one_of_occupied η hη h
    omega
theorem gapNextPositive_iff_secondVacant (η:ℤ→Bool) (hη:labTwoSided η) (h0:gapSequence η 0=0):
    0<gapSequence η 1↔palmOccupation η 2=false:=by
  have H1:=orderPosition_one_of_occupied η hη ((gapZero_iff_nextOccupied η hη).mp h0)
  have H:=orderPosition_step η 1
  rw [H1,show (1:ℤ)+1=2 by norm_num] at H
  constructor
  · intro h
    have h2:2<orderPosition η 2:=by omega
    exact orderPosition_between_vacant η hη.1 hη.2 1 2 (by rw [H1];norm_num) h2
  · intro h
    by_contra! hh
    have h2:orderPosition η 2=2:=by omega
    have E:=orderPosition_occupied η hη.1 hη.2 2
    rw [h2,h] at E
    contradiction
theorem gapPrevPositive_iff_prevVacant (η:ℤ→Bool) (hη:labTwoSided η):
    0<gapSequence η (-1)↔palmOccupation η (-1)=false:=by
  have H:=orderPosition_step η (-1)
  rw [show (-1:ℤ)+1=0 by norm_num,orderPosition_zero] at H
  constructor
  · intro h
    have h2:orderPosition η (-1)< -1:=by omega
    exact orderPosition_between_vacant η hη.1 hη.2 (-1) (-1) h2 (by rw [show (-1:ℤ)+1=0 by norm_num,orderPosition_zero];norm_num)
  · intro h
    by_contra! hh
    have h2:orderPosition η (-1)= -1:=by omega
    have E:=orderPosition_occupied η hη.1 hη.2 (-1)
    rw [h2,h] at E
    contradiction
theorem gapVacancyWeight_patterns (η:ℤ→Bool) (hη:labTwoSided η):
    gapVacancyWeight (gapSequence η)=(tagVacancyPatternLeft.indicator (fun _=>(1:ℝ)) η)+(tagVacancyPatternRight.indicator (fun _=>(1:ℝ)) η):=by
  unfold gapVacancyWeight
  by_cases h0:gapSequence η 0=0
  · have h1:η∈{η:ℤ→Bool|palmOccupation η 1=true}:=(gapZero_iff_nextOccupied η hη).mp h0
    rw [if_pos h0]
    simp_rw [gapPrevPositive_iff_prevVacant η hη,gapNextPositive_iff_secondVacant η hη h0]
    change palmOccupation η 1=true at h1
    by_cases hL:palmOccupation η (-1)=false<;>by_cases hR:palmOccupation η 2=false<;>
      simp [tagVacancyPatternLeft,tagVacancyPatternRight,hη,h1,hL,hR]
  · have h1:¬palmOccupation η 1=true:=fun H=>h0 ((gapZero_iff_nextOccupied η hη).mpr H)
    simp [h0,tagVacancyPatternLeft,tagVacancyPatternRight,h1,hη]
#print axioms gapZero_iff_nextOccupied
#print axioms gapNextPositive_iff_secondVacant
#print axioms gapPrevPositive_iff_prevVacant
#print axioms gapVacancyWeight_patterns
end
end ASEP1D
