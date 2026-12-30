import IwaniecActualHodgeDegreeSubspaces
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped ENNReal
namespace IwaniecMartin
variable {n:ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local instance : InnerProductSpace ℝ W:=InnerProductSpace.rclikeToReal ℂ W
variable (p:ℝ≥0∞) [Fact (1≤p)]
local notation "L" => Lp W p (volume:Measure V)
def actualComplexHodgeDegreeRestriction (hpt:p≠⊤) (T:L→L[ℂ]L) (hT:ActualHodgeAgreement p T) (k:ℕ) :
    actualComplexDegreeLp (n:=n) p k→L[ℂ]actualComplexDegreeLp (n:=n) p k := by
  let D := actualComplexDegreeLp (n:=n) p k
  have h (x:D):T (x:L)∈D := by
    exact (actual_complex_degree_Lp_mem_iff (n:=n) p k _).mpr
      (actual_Hodge_Lp_preserves_degree_of_agreement p hpt T hT k (x:L)
        ((actual_complex_degree_Lp_mem_iff (n:=n) p k (x:L)).mp x.property))
  exact (T.comp D.subtypeL).codRestrict D h

def actualRealHodgeDegreeRestriction (hpt:p≠⊤) (T:L→L[ℂ]L) (hT:ActualHodgeAgreement p T) (k:ℕ) :
    actualRealDegreeLp (n:=n) p k→L[ℝ]actualRealDegreeLp (n:=n) p k := by
  let D:=actualRealDegreeLp (n:=n) p k
  have h (x:D):T (x:L)∈D := by
    have hx:=(actual_real_degree_Lp_mem_iff (n:=n) p k (x:L)).mp x.property
    exact (actual_real_degree_Lp_mem_iff (n:=n) p k _).mpr
      ⟨actual_Hodge_Lp_preserves_degree_of_agreement p hpt T hT k (x:L) hx.1,
       actual_Hodge_Lp_preserves_real_of_agreement p hpt T hT (x:L) hx.2⟩
  exact ((T.restrictScalars ℝ).comp D.subtypeL).codRestrict D h

def actualRealHodgeRestriction (hpt:p≠⊤) (T:L→L[ℂ]L) (hT:ActualHodgeAgreement p T) :
    actualRealLpSubmodule (n:=n) p→L[ℝ]actualRealLpSubmodule (n:=n) p := by
  let D:=actualRealLpSubmodule (n:=n) p
  have h (x:D):T (x:L)∈D :=
    (actual_real_Lp_mem_iff (n:=n) p _).mpr
      (actual_Hodge_Lp_preserves_real_of_agreement p hpt T hT (x:L)
        ((actual_real_Lp_mem_iff (n:=n) p (x:L)).mp x.property))
  exact ((T.restrictScalars ℝ).comp D.subtypeL).codRestrict D h

#print axioms IwaniecMartin.actualComplexHodgeDegreeRestriction
#print axioms IwaniecMartin.actualRealHodgeDegreeRestriction
#print axioms IwaniecMartin.actualRealHodgeRestriction
end IwaniecMartin
