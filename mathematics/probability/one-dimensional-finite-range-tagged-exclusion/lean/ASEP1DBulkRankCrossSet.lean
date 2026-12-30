import ASEP1DPairGateMean
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
def tagBetween (z:ℤ):Finset ℤ:=Finset.Ioo (min 0 z) (max 0 z)
def bulkCrossSet (z:ℤ):Finset ℤ:=Finset.Ioo (min 0 (-z)) (max 0 (-z))
def orientation (z:ℤ):ℝ:=if 0<z then 1 else -1
theorem bulkCrossSet_iff (z a:ℤ):
    a∈bulkCrossSet z↔a≠0∧a+z≠0∧jumpCurrent 0 a (a+z)≠0:=by
  unfold bulkCrossSet
  rw [Finset.mem_Ioo,jumpCurrent_crossing_sign]
  split_ifs <;> omega
theorem bulkCrossSet_subset (z:ℤ):bulkCrossSet z⊆rankBulkSites z:=by
  intro a ha
  unfold bulkCrossSet at ha
  unfold rankBulkSites
  rw [Finset.mem_Ioo] at ha
  rw [Finset.mem_Icc]
  by_cases hz:0≤z
  · rw [abs_of_nonneg hz];omega
  · rw [abs_of_nonpos (by omega:z≤0)];omega
theorem bulkCross_rank (z a:ℤ) (h:a∈bulkCrossSet z):
    (relBulkRankIncrement a z:ℝ)= -orientation z:=by
  unfold relBulkRankIncrement orientation
  rw [jumpCurrent_crossing_sign]
  unfold bulkCrossSet at h
  rw [Finset.mem_Ioo] at h
  split_ifs <;> try norm_num <;> omega
theorem bulkCross_card (z:ℤ):(bulkCrossSet z).card=(tagBetween z).card:=by
  unfold bulkCrossSet tagBetween
  rw [Int.card_Ioo,Int.card_Ioo]
  congr 1;omega
theorem bulkDrift_term_eq (z a:ℤ) (η:ℤ→Bool):
    (if bulkGate z a η then (relBulkRankIncrement a z:ℝ) else 0)=
      if a∈bulkCrossSet z then -orientation z*pairIndicator (squeeze a) (squeeze (a+z)) η else 0:=by
  by_cases hc:a∈bulkCrossSet z
  · obtain ⟨ha,haz,hc'⟩:=(bulkCrossSet_iff z a).mp hc
    rw [if_pos hc,bulkCross_rank z a hc]
    have hneg:a≠ -z:=by omega
    simp only [bulkGate,ha,hneg,or_self,if_false,pairIndicator]
    cases h1:η (squeeze a) <;> cases h2:η (squeeze (a+z)) <;> simp [h1,h2]
  · rw [if_neg hc]
    split_ifs with hg
    · obtain ⟨ha,haz,_,_⟩:=bulkGate_true z a η hg
      have hn:jumpCurrent 0 a (a+z)=0:=by
        by_contra! H;exact hc ((bulkCrossSet_iff z a).mpr ⟨ha,haz,H⟩)
      simp [relBulkRankIncrement,hn]
    · rfl
theorem bulkDrift_direction_eq (z:ℤ) (η:ℤ→Bool):
    (∑a∈rankBulkSites z,if bulkGate z a η then (relBulkRankIncrement a z:ℝ) else 0)=
      -orientation z*∑a∈bulkCrossSet z,pairIndicator (squeeze a) (squeeze (a+z)) η:=by
  simp_rw [bulkDrift_term_eq]
  have he:(∑a∈rankBulkSites z,if a∈bulkCrossSet z then -orientation z*pairIndicator (squeeze a) (squeeze (a+z)) η else 0)=
      ∑a∈bulkCrossSet z,-orientation z*pairIndicator (squeeze a) (squeeze (a+z)) η:=by
    rw [←Finset.sum_filter]
    congr 1
    ext a;simp only [Finset.mem_filter]
    exact ⟨fun h=>h.2,fun h=>⟨bulkCrossSet_subset z h,h⟩⟩
  rw [he,Finset.mul_sum]
#print axioms bulkCrossSet_iff
#print axioms bulkCrossSet_subset
#print axioms bulkCross_rank
#print axioms bulkCross_card
#print axioms bulkDrift_term_eq
#print axioms bulkDrift_direction_eq
end
end ASEP1D
