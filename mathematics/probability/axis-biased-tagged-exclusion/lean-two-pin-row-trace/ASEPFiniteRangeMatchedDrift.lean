import ASEPFiniteRangePerturbationStrongFixedPoint
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeDirection (i:Fin 4):Site:=actualPalmDirection (actualNearestTagKind i)

def asepFiniteRangeUnitSupport:Finset Site:=Finset.univ.image asepFiniteRangeDirection

def asepFiniteRangeRateMean (S:Finset Site) (p:Site→ℝ) (k:Fin 2):ℝ:=
  ∑z∈S,p z*(actualPalmSiteAxis k z:ℝ)

def asepMatchedNearestRate (v:Fin 2→ℝ) (M:ℝ) (z:Site):ℝ:=
  if z=(1,0) then M+v 0/2 else if z=(-1,0) then M-v 0/2
  else if z=(0,1) then M+v 1/2 else if z=(0,-1) then M-v 1/2 else 0

theorem asepUnitSupportExact:
    asepFiniteRangeUnitSupport={((1,0):Site),(-1,0),(0,1),(0,-1)}:=by decide

theorem asepMatchedNearestRateSupport (v:Fin 2→ℝ) (M:ℝ) (z:Site)
    (hz:z∉asepFiniteRangeUnitSupport):asepMatchedNearestRate v M z=0:=by
  rw [asepUnitSupportExact] at hz
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz
  simp [asepMatchedNearestRate,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]

theorem asepMatchedNearestRatePositive (v:Fin 2→ℝ) (M:ℝ) (hM:∀k,|v k|/2<M)
    (z:Site):0≤asepMatchedNearestRate v M z∧(z∈asepFiniteRangeUnitSupport→0<asepMatchedNearestRate v M z):=by
  unfold asepMatchedNearestRate
  have h0:=abs_le.mp (show |v 0|≤2*M by linarith [hM 0])
  have h1:=abs_le.mp (show |v 1|≤2*M by linarith [hM 1])
  split_ifs with h h' h'' h'''
  · constructor <;> try intro 
    all_goals linarith [neg_abs_le (v 0),hM 0]
  · constructor <;> try intro 
    all_goals linarith [le_abs_self (v 0),hM 0]
  · constructor <;> try intro 
    all_goals linarith [neg_abs_le (v 1),hM 1]
  · constructor <;> try intro 
    all_goals linarith [le_abs_self (v 1),hM 1]
  · refine ⟨le_rfl,?_⟩
    rw [asepUnitSupportExact]
    simp [h,h',h'',h''']

theorem asepMatchedNearestRateMean (v:Fin 2→ℝ) (M:ℝ) (k:Fin 2):
    asepFiniteRangeRateMean asepFiniteRangeUnitSupport (asepMatchedNearestRate v M) k=v k:=by
  rw [asepFiniteRangeRateMean,asepUnitSupportExact]
  fin_cases k <;> norm_num [asepMatchedNearestRate,actualPalmSiteAxis,Finset.sum_insert,Finset.sum_singleton] <;> ring

theorem asepMatchedNearestRateMeanOnSupport (v:Fin 2→ℝ) (M:ℝ) (k:Fin 2)
    (S:Finset Site) (hS:asepFiniteRangeUnitSupport⊆S):
    asepFiniteRangeRateMean S (asepMatchedNearestRate v M) k=v k:=by
  rw [←asepMatchedNearestRateMean v M k]
  unfold asepFiniteRangeRateMean
  symm
  apply Finset.sum_subset hS
  intro x hx hnot
  rw [asepMatchedNearestRateSupport v M x hnot,zero_mul]

theorem asepFiniteRangeMeanNeutralDifference (p:Site→ℝ) (S:Finset Site)
    (hS:asepFiniteRangeUnitSupport⊆S) (M:ℝ) (k:Fin 2):
    let v:=asepFiniteRangeRateMean S p
    asepFiniteRangeRateMean S (fun z=>p z-asepMatchedNearestRate v M z) k=0:=by
  intro v
  unfold asepFiniteRangeRateMean
  simp_rw [sub_mul,Finset.sum_sub_distrib]
  change v k-asepFiniteRangeRateMean S (asepMatchedNearestRate v M) k=0
  rw [asepMatchedNearestRateMeanOnSupport v M k S hS,sub_self]

#print axioms asepFiniteRangeDirection
#print axioms asepFiniteRangeUnitSupport
#print axioms asepFiniteRangeRateMean
#print axioms asepMatchedNearestRate
#print axioms asepUnitSupportExact
#print axioms asepMatchedNearestRateSupport
#print axioms asepMatchedNearestRatePositive
#print axioms asepMatchedNearestRateMean
#print axioms asepMatchedNearestRateMeanOnSupport
#print axioms asepFiniteRangeMeanNeutralDifference
end
end ASEPTwoPin
