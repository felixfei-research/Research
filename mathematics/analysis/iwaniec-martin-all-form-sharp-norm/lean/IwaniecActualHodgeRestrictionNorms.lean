import IwaniecActualHodgeRestrictionDefs
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 120000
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

theorem actual_complex_Hodge_degree_norm_upper (hpt:p≠⊤) (T:L→L[ℂ]L) (hT:ActualHodgeAgreement p T) (k:ℕ) :
    ‖actualComplexHodgeDegreeRestriction (n:=n) p hpt T hT k‖≤‖T‖ := by
  let A:actualComplexDegreeLp (n:=n) p k→L[ℂ]actualComplexDegreeLp (n:=n) p k :=
    actualComplexHodgeDegreeRestriction p hpt T hT k
  change ‖A‖≤‖T‖
  apply ContinuousLinearMap.opNorm_le_bound A (norm_nonneg T)
  intro x
  change ‖T x.1‖≤‖T‖*‖x.1‖
  exact T.le_opNorm x.1

theorem actual_real_Hodge_degree_norm_upper (hpt:p≠⊤) (T:L→L[ℂ]L) (hT:ActualHodgeAgreement p T) (k:ℕ) :
    ‖actualRealHodgeDegreeRestriction (n:=n) p hpt T hT k‖≤‖T‖ := by
  let A:actualRealDegreeLp (n:=n) p k→L[ℝ]actualRealDegreeLp (n:=n) p k :=
    actualRealHodgeDegreeRestriction p hpt T hT k
  change ‖A‖≤‖T‖
  apply ContinuousLinearMap.opNorm_le_bound A (norm_nonneg T)
  intro x
  change ‖T x.1‖≤‖T‖*‖x.1‖
  exact T.le_opNorm x.1

theorem actual_real_Hodge_norm_upper (hpt:p≠⊤) (T:L→L[ℂ]L) (hT:ActualHodgeAgreement p T) :
    ‖actualRealHodgeRestriction (n:=n) p hpt T hT‖≤‖T‖ := by
  let A:actualRealLpSubmodule (n:=n) p→L[ℝ]actualRealLpSubmodule (n:=n) p :=
    actualRealHodgeRestriction p hpt T hT
  change ‖A‖≤‖T‖
  apply ContinuousLinearMap.opNorm_le_bound A (norm_nonneg T)
  intro x
  change ‖T x.1‖≤‖T‖*‖x.1‖
  exact T.le_opNorm x.1

theorem actual_complex_Hodge_degree_endpoints (hpt:p≠⊤) (T:L→L[ℂ]L) (hT:ActualHodgeAgreement p T)
    (k:ℕ) (hk:k=0 ∨ k=n+1) (f:actualComplexDegreeLp (n:=n) p k) :
    ‖actualComplexHodgeDegreeRestriction (n:=n) p hpt T hT k f‖=‖f‖ := by
  change ‖T f.1‖=‖f.1‖
  have h:∀ᵐ x:V ∂volume,ActualComplexExteriorDegree k (f.1 x):=(actual_complex_degree_Lp_mem_iff (n:=n) p k f.1).mp f.property
  rcases hk with rfl|rfl
  · rw [actual_Hodge_Lp_degree_zero_of_agreement p hpt T hT _ h,norm_neg]
  · rw [actual_Hodge_Lp_degree_top_of_agreement p hpt T hT _ h]

theorem actual_real_Hodge_degree_endpoints (hpt:p≠⊤) (T:L→L[ℂ]L) (hT:ActualHodgeAgreement p T)
    (k:ℕ) (hk:k=0 ∨ k=n+1) (f:actualRealDegreeLp (n:=n) p k) :
    ‖actualRealHodgeDegreeRestriction (n:=n) p hpt T hT k f‖=‖f‖ := by
  change ‖T f.1‖=‖f.1‖
  have h:∀ᵐ x:V ∂volume,ActualComplexExteriorDegree k (f.1 x):=((actual_real_degree_Lp_mem_iff (n:=n) p k f.1).mp f.property).1
  rcases hk with rfl|rfl
  · rw [actual_Hodge_Lp_degree_zero_of_agreement p hpt T hT _ h,norm_neg]
  · rw [actual_Hodge_Lp_degree_top_of_agreement p hpt T hT _ h]

#print axioms IwaniecMartin.actual_complex_Hodge_degree_norm_upper
#print axioms IwaniecMartin.actual_real_Hodge_degree_norm_upper
#print axioms IwaniecMartin.actual_real_Hodge_norm_upper
#print axioms IwaniecMartin.actual_complex_Hodge_degree_endpoints
#print axioms IwaniecMartin.actual_real_Hodge_degree_endpoints
end IwaniecMartin
