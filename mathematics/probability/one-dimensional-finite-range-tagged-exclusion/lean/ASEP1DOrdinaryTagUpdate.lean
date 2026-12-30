import ASEP1DGeometricRightGap
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def tagUpdate (z:ℤ) (η:ℤ→Bool):ℤ→Bool:=
  fun x=>if !(η (squeeze z)) then η (physicalTagIndex z x) else η x
def labOccupation (X:ℤ) (η:ℤ→Bool) (x:ℤ):Bool:=palmOccupation η (x-X)
theorem acceptedTagOccupation (z:ℤ) (hz:z≠0) (η:ℤ→Bool) (hgate:η (squeeze z)=false) (r:ℤ):
    palmOccupation (tagUpdate z η) r=
      if r=0 then true else if r= -z then false else palmOccupation η (r+z):=by
  by_cases hr:r=0
  · simp [hr,palmOccupation]
  · unfold palmOccupation
    rw [if_neg hr,if_neg hr]
    simp only [tagUpdate,hgate,Bool.not_false,ite_true,physicalTagIndex,unsqueeze_squeeze r hr]
    by_cases he:r= -z
    · simp [he,hgate]
    · have hn:r+z≠0:=by omega
      simp [he,hn]
theorem acceptedTagLabUpdate (X z:ℤ) (hz:z≠0) (η:ℤ→Bool) (hgate:η (squeeze z)=false) (x:ℤ):
    labOccupation (X+z) (tagUpdate z η) x=
      if x=X+z then true else if x=X then false else labOccupation X η x:=by
  unfold labOccupation
  rw [acceptedTagOccupation z hz η hgate]
  have h0:x-(X+z)=0↔x=X+z:=by omega
  have h1:x-(X+z)= -z↔x=X:=by omega
  have h2:x-(X+z)+z=x-X:=by omega
  simp only [h0,h1,h2]
theorem actualAcceptedTagLabUpdate (X z:ℤ) (hz:z≠0) (η:Site→Bool)
    (hgate:asepFiniteRangeArrowGate (lineSite z,none) η=true) (x:ℤ):
    labOccupation (X+z) (lineConfig (asepFiniteRangeArrowUpdate (lineSite z,none) η)) x=
      if x=X+z then true else if x=X then false else labOccupation X (lineConfig η) x:=by
  rw [tag_gate_line] at hgate
  have hg:lineConfig η (squeeze z)=false:=by
    cases h:lineConfig η (squeeze z) <;> simp_all
  rw [tag_update_line z hz η]
  exact acceptedTagLabUpdate X z hz (lineConfig η) hg x
#print axioms acceptedTagOccupation
#print axioms acceptedTagLabUpdate
#print axioms actualAcceptedTagLabUpdate
end
end ASEP1D
