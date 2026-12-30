import ASEP1DGeneralRankLocalEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem generating_singleLength_nearest (S:Finset ℤ) (p:ℤ→ℝ) (hS:0∉S) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (hOne:¬∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b):
    ∀z∈S,0<p z→z=1∨z= -1:=by
  have hNon (z:ℤ) (hz:labSignedPositive S p z):z≠0:=by
    intro h
    subst z
    rcases hz with h|h
    · exact hS h.1
    · exact hS (by simpa using h.1)
  obtain ⟨l,hl,hL⟩:=labGeneratingWord S p hgen
  cases l with
  | nil=>simp at hl
  | cons a l=>
    have hA:=hL a List.mem_cons_self
    have ha:=hNon a hA
    have hSame(z:ℤ)(hz:labSignedPositive S p z):z=a∨z= -a:=by
      by_contra! H
      exact hOne ⟨a,z,ha,hNon z hz,H.1,H.2,hA,hz⟩
    have hd:a∣(a::l).sum:=List.dvd_sum fun z hz=>by
      rcases hSame z (hL z hz) with rfl|rfl
      · exact dvd_refl _
      · simp
    rw [hl] at hd
    have hUnit:IsUnit a:=isUnit_of_dvd_one hd
    have ha1:=Int.isUnit_iff.mp hUnit
    intro z hz hpz
    rcases hSame z (Or.inl ⟨hz,hpz⟩) with rfl|rfl
    · exact ha1
    · rcases ha1 with h|h <;> simp [h]
theorem nearest_tagBetween_empty (z:ℤ) (hz:z=1∨z= -1):tagBetween z=∅:=by
  ext x
  simp only [tagBetween,Finset.mem_Ioo,Finset.notMem_empty,iff_false]
  rcases hz with rfl|rfl <;> omega
theorem nearest_bulkCrossSet_empty (z:ℤ) (hz:z=1∨z= -1):bulkCrossSet z=∅:=by
  ext x
  simp only [bulkCrossSet,Finset.mem_Ioo,Finset.notMem_empty,iff_false]
  rcases hz with rfl|rfl <;> omega
theorem nearest_rankDrift_zero (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hNear:∀z∈S,0<p z→z=1∨z= -1) (η:ℤ→Bool):rankDrift S p η=0:=by
  unfold rankDrift rankTagDrift rankBulkDrift
  have h1:∑z∈S,p z*(if η (squeeze z)=false then (relTagRankIncrement η z:ℝ) else 0)=0:=by
    apply Finset.sum_eq_zero
    intro z hz
    by_cases h:p z=0
    · simp [h]
    have hN:=hNear z hz (lt_of_le_of_ne (hp z) (Ne.symm h))
    have hE:strictBetweenCount (palmOccupation η) 0 z=0:=by
      change ∑x∈tagBetween z,occupationInt (palmOccupation η) x=0
      rw [nearest_tagBetween_empty z hN];simp
    simp [relTagRankIncrement,hE]
  have h2:∑z∈S,p z*(∑a∈rankBulkSites z,if bulkGate z a η then (relBulkRankIncrement a z:ℝ) else 0)=0:=by
    apply Finset.sum_eq_zero
    intro z hz
    by_cases h:p z=0
    · simp [h]
    have hN:=hNear z hz (lt_of_le_of_ne (hp z) (Ne.symm h))
    rw [bulkDrift_direction_eq,nearest_bulkCrossSet_empty z hN]
    simp
  rw [h1,h2,add_zero]
theorem nearest_rankSquareCoefficient_zero (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hNear:∀z∈S,0<p z→z=1∨z= -1) (η:ℤ→Bool):rankSquareCoefficient S p η=0:=by
  have H:rankSquareCoefficientBound S p=0:=by
    unfold rankSquareCoefficientBound
    apply Finset.sum_eq_zero
    intro z hz
    by_cases h:p z=0
    · simp [h]
    have hN:=hNear z hz (lt_of_le_of_ne (hp z) (Ne.symm h))
    rw [nearest_tagBetween_empty z hN,nearest_bulkCrossSet_empty z hN]
    simp
  have J:=rankSquareCoefficient_bound S p hp η
  rw [H] at J
  exact abs_eq_zero.mp (le_antisymm J (abs_nonneg _))
#print axioms generating_singleLength_nearest
#print axioms nearest_tagBetween_empty
#print axioms nearest_bulkCrossSet_empty
#print axioms nearest_rankDrift_zero
#print axioms nearest_rankSquareCoefficient_zero
end
end ASEP1D
