import ASEP1DActualTagMean
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
def occupationInt (ζ:ℤ→Bool) (x:ℤ):ℤ:=if ζ x then 1 else 0
def ordinaryJump (ζ:ℤ→Bool) (a b:ℤ):ℤ→Bool:=fun x=>if x=b then true else if x=a then false else ζ x
def intervalCutWeight (x y r:ℤ):ℤ := leftIndicator y r-leftIndicator x r
def orderedIntervalCount (ζ:ℤ→Bool) (x y:ℤ):ℤ:=
  ∑r∈Finset.Ioc (min x y) (max x y),intervalCutWeight x y r*occupationInt ζ r
theorem intervalCutWeight_outside (x y r:ℤ) (h:r∉Finset.Ioc (min x y) (max x y)):
    intervalCutWeight x y r=0:=by
  unfold intervalCutWeight leftIndicator
  have hn:¬(min x y<r∧r≤max x y):=by simpa using h
  split_ifs <;> omega
theorem ordinaryJump_int (ζ:ℤ→Bool) (a b r:ℤ) (ha:ζ a=true) (hb:ζ b=false):
    occupationInt (ordinaryJump ζ a b) r-occupationInt ζ r=
      (if r=b then 1 else 0)-(if r=a then 1 else 0):=by
  have hab:a≠b:=by intro h;subst b;rw [ha] at hb;contradiction
  unfold occupationInt ordinaryJump
  by_cases h:r=b
  · subst r;simp [hb,Ne.symm hab]
  · by_cases he:r=a
    · subst r;simp [ha,hab]
    · simp [h,he]
theorem cutWeight_sum_single (x y a:ℤ):
    (∑r∈Finset.Ioc (min x y) (max x y),intervalCutWeight x y r*(if r=a then 1 else 0))=intervalCutWeight x y a:=by
  classical
  by_cases ha:a∈Finset.Ioc (min x y) (max x y)
  · rw [Finset.sum_eq_single a]
    · simp
    · intro r hr he;simp [he]
    · exact fun h=>False.elim (h ha)
  · rw [intervalCutWeight_outside x y a ha]
    apply Finset.sum_eq_zero
    intro r hr
    have he:r≠a:=fun h=>ha (h▸hr)
    simp [he]
theorem localCutConservation (ζ:ℤ→Bool) (a b x y:ℤ) (ha:ζ a=true) (hb:ζ b=false):
    orderedIntervalCount (ordinaryJump ζ a b) x y-orderedIntervalCount ζ x y=
      jumpCurrent x a b-jumpCurrent y a b:=by
  unfold orderedIntervalCount
  rw [←Finset.sum_sub_distrib]
  simp_rw [←mul_sub,ordinaryJump_int ζ a b _ ha hb,mul_sub,Finset.sum_sub_distrib,cutWeight_sum_single]
  unfold intervalCutWeight jumpCurrent
  ring
theorem orderedIntervalCount_same (ζ:ℤ→Bool) (x:ℤ):orderedIntervalCount ζ x x=0:=by
  simp [orderedIntervalCount,intervalCutWeight]
theorem localRankBulkJump (ζ:ℤ→Bool) (a b X:ℤ):
    orderedIntervalCount (ordinaryJump ζ a b) X X-jumpCurrent X a b= -jumpCurrent X a b:=by
  rw [orderedIntervalCount_same,zero_sub]
#print axioms intervalCutWeight_outside
#print axioms ordinaryJump_int
#print axioms cutWeight_sum_single
#print axioms localCutConservation
#print axioms orderedIntervalCount_same
#print axioms localRankBulkJump
end
end ASEP1D
