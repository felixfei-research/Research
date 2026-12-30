import ASEP1DLocalCutConservation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
inductive PhysicalHistory (initial:ℤ→Bool): (ℤ→Bool)→(ℤ→ℤ)→ℤ→Prop
  | start : PhysicalHistory initial initial (fun _=>0) 0
  | push {ζ:ℤ→Bool} {net:ℤ→ℤ} {X:ℤ} (h:PhysicalHistory initial ζ net X)
      (a b:ℤ) (ha:ζ a=true) (hb:ζ b=false) :
      PhysicalHistory initial (ordinaryJump ζ a b) (fun x=>net x+jumpCurrent x a b) (if X=a then b else X)
theorem physicalHistory_conservation {initial ζ:ℤ→Bool} {net:ℤ→ℤ} {X:ℤ} (h:PhysicalHistory initial ζ net X) (x y:ℤ):
    orderedIntervalCount ζ x y+net y-net x=orderedIntervalCount initial x y:=by
  induction h with
  | start=>simp
  | @push ζ net X h a b ha hb ih=>
    simp only
    have he:=localCutConservation ζ a b x y ha hb
    omega
theorem physicalHistory_tagOccupied {initial ζ:ℤ→Bool} {net:ℤ→ℤ} {X:ℤ} (h:PhysicalHistory initial ζ net X) (hi:initial 0=true):
    ζ X=true:=by
  induction h with
  | start=>exact hi
  | @push ζ net X h a b ha hb ih=>
    by_cases he:X=a
    · simp [he,ordinaryJump]
    · have hne:X≠b:=by intro H;subst b;rw [ih] at hb;contradiction
      simp [he,ordinaryJump,hne,ih]
def anchoredOrderRank (ζ:ℤ→Bool) (net:ℤ→ℤ) (x:ℤ):ℤ:=
  orderedIntervalCount ζ 0 x-net 0
def physicalAnchoredCurrent (initial:ℤ→Bool) (net:ℤ→ℤ) (x:ℤ):ℤ:=
  net x-orderedIntervalCount initial 0 x
theorem physicalHistory_rank_current {initial ζ:ℤ→Bool} {net:ℤ→ℤ} {X:ℤ} (h:PhysicalHistory initial ζ net X) (x:ℤ):
    anchoredOrderRank ζ net x= -physicalAnchoredCurrent initial net x:=by
  have he:=physicalHistory_conservation h 0 x
  unfold anchoredOrderRank physicalAnchoredCurrent
  omega
def physicalCenteredHeight (initial:ℤ→Bool) (net:ℤ→ℤ) (ρ j t:ℝ) (x:ℤ):ℝ:=
  (physicalAnchoredCurrent initial net x:ℝ)-j*t+ρ*x
theorem physicalHistory_centered_inversion {initial ζ:ℤ→Bool} {net:ℤ→ℤ} {X:ℤ} (h:PhysicalHistory initial ζ net X) (ρ j v t:ℝ) (hj:j=ρ*v):
    ρ*((X:ℝ)-v*t)=(anchoredOrderRank ζ net X:ℝ)+physicalCenteredHeight initial net ρ j t X:=by
  have he:((anchoredOrderRank ζ net X:ℤ):ℝ)=-(physicalAnchoredCurrent initial net X:ℝ):=by
    exact_mod_cast physicalHistory_rank_current h X
  unfold physicalCenteredHeight
  rw [he,hj];ring
#print axioms physicalHistory_conservation
#print axioms physicalHistory_tagOccupied
#print axioms physicalHistory_rank_current
#print axioms physicalHistory_centered_inversion
end
end ASEP1D
