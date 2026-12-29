import ASEPActualDegreeOneBulkVerticalStrip
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualDegreeOneStripLowerPhysical (j:ℕ):
    squeezeSite ((j:ℤ)+1,-1)=actualDegreeOneStripL (j+1) ∧
      squeezeSite ((j:ℤ)+1,-1)+(0,1)=(actualDegreeOneStripM (j+1)) ∧
      squeezeSite (((j:ℤ)+1,-1)+(0,1))=actualDegreeOneStripM j:=by
  have hj:0<(j:ℤ)+1:=by omega
  simp [squeezeSite,actualDegreeOneStripL,actualDegreeOneStripM,hj]
  <;> omega

theorem actualDegreeOneStripUpperPhysical (j:ℕ):
    squeezeSite ((j:ℤ)+1,0)=actualDegreeOneStripM j ∧
      squeezeSite (((j:ℤ)+1,0)+(0,1))=actualDegreeOneStripH (j+1):=by
  have hj:0<(j:ℤ)+1:=by omega
  simp [squeezeSite,actualDegreeOneStripM,actualDegreeOneStripH,hj]
  <;> omega

theorem actualDegreeOneStripPhysicalMarks (ρ:ℝ) (u:JointOrbitSeq) (j:ℕ):
    actualPalmBulkSiteOperator ρ (0,1) ((j:ℤ)+1,-1) (actualDegreeOneCloudCoeff u)=
      actualBulkDirectedMarkOperator ρ (actualDegreeOneStripL (j+1)) (actualDegreeOneStripM j) (actualDegreeOneCloudCoeff u) ∧
    actualPalmBulkSiteOperator ρ (0,1) ((j:ℤ)+1,0) (actualDegreeOneCloudCoeff u)=
      actualBulkDirectedMarkOperator ρ (actualDegreeOneStripM j) (actualDegreeOneStripH (j+1)) (actualDegreeOneCloudCoeff u):=by
  have hL:=actualDegreeOneStripLowerPhysical j
  have hU:=actualDegreeOneStripUpperPhysical j
  have hn:(((j:ℤ)+1,-1):Site)≠(0,0) ∧ (((j:ℤ)+1,-1):Site)≠ -(0,1):=by
    constructor
    · intro h;have hh:=congrArg Prod.fst h;change (j:ℤ)+1=0 at hh;omega
    · intro h;have hh:=congrArg Prod.fst h;change (j:ℤ)+1=0 at hh;omega
  have hN:(((j:ℤ)+1,0):Site)≠(0,0) ∧ (((j:ℤ)+1,0):Site)≠ -(0,1):=by
    constructor
    · intro h;have hh:=congrArg Prod.fst h;change (j:ℤ)+1=0 at hh;omega
    · intro h;have hh:=congrArg Prod.fst h;change (j:ℤ)+1=0 at hh;omega
  constructor
  · unfold actualPalmBulkSiteOperator
    rw [if_neg (by tauto),hL.1,hL.2.2]
  · unfold actualPalmBulkSiteOperator
    rw [if_neg (by tauto),hU.1,hU.2]

theorem actualDegreeOneStripDeleted (ρ:ℝ) (u:JointOrbitSeq):
    actualPalmBulkSiteOperator ρ (0,1) (0,-1) (actualDegreeOneCloudCoeff u)=0 ∧
    actualPalmBulkSiteOperator ρ (0,1) (0,0) (actualDegreeOneCloudCoeff u)=0 ∧
    actualPalmBulkSiteOperator ρ (1,0) (-1,0) (actualDegreeOneCloudCoeff u)=0 ∧
    actualPalmBulkSiteOperator ρ (1,0) (0,0) (actualDegreeOneCloudCoeff u)=0:=by
  unfold actualPalmBulkSiteOperator
  norm_num

#print axioms actualDegreeOneStripPhysicalMarks
#print axioms actualDegreeOneStripDeleted
end
end ASEPTwoPin
