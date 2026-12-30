import ASEP1DPalmPatternProbability
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def gapEndpoint (g:ℕ→ℕ) (i:ℕ):ℕ:=∑j∈Finset.range i,(g j+1)+g i
theorem gapEndpoint_strictMono (g:ℕ→ℕ):StrictMono (gapEndpoint g):=by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold gapEndpoint
  rw [Finset.sum_range_succ]
  omega
def gapEndpointEmbedding (g:ℕ→ℕ):ℕ↪ℤ:=⟨fun i=>(gapEndpoint g i:ℤ),by
  intro i j h
  apply (gapEndpoint_strictMono g).injective
  change (gapEndpoint g i:ℤ)=(gapEndpoint g j:ℤ) at h
  exact_mod_cast h⟩
def gapOccupied (g:ℕ→ℕ) (m:ℕ):Finset ℤ:=(Finset.range m).map (gapEndpointEmbedding g)
def gapTotalLength (g:ℕ→ℕ) (m:ℕ):ℕ:=∑j∈Finset.range m,(g j+1)
def gapVacant (g:ℕ→ℕ) (m:ℕ):Finset ℤ:=rightBlock 0 (gapTotalLength g m)\gapOccupied g m
theorem gapOccupied_subset (g:ℕ→ℕ) (m:ℕ):gapOccupied g m⊆rightBlock 0 (gapTotalLength g m):=by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  apply Finset.mem_map.mpr
  refine ⟨gapEndpoint g i,Finset.mem_range.mpr ?_,by simp [gapEndpointEmbedding]⟩
  have hle:(∑j∈Finset.range (i+1),(g j+1))≤gapTotalLength g m:=by
    unfold gapTotalLength
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact Finset.mem_range.mpr (by have hi' : i < m:=Finset.mem_range.mp hi; have hj' : j < i+1:=Finset.mem_range.mp hj;omega)
    · intro j _ _;omega
  rw [Finset.sum_range_succ] at hle
  unfold gapEndpoint
  omega
theorem gapOccupied_card (g:ℕ→ℕ) (m:ℕ):(gapOccupied g m).card=m:=by
  simp [gapOccupied]
theorem gapVacant_disjoint (g:ℕ→ℕ) (m:ℕ):Disjoint (gapOccupied g m) (gapVacant g m):=by
  simp [gapVacant,Finset.disjoint_sdiff]
theorem gapVacant_card (g:ℕ→ℕ) (m:ℕ):(gapVacant g m).card=∑j∈Finset.range m,g j:=by
  unfold gapVacant
  rw [Finset.card_sdiff_of_subset (gapOccupied_subset g m),gapOccupied_card]
  simp [rightBlock,gapTotalLength,Finset.sum_add_distrib]
def gapPrefixEvent (g:ℕ→ℕ) (m:ℕ):Set (ℤ→Bool):=patternEvent (gapOccupied g m) (gapVacant g m)
theorem gapPrefixProduct (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (g:ℕ→ℕ) (m:ℕ):
    palmMeasure ρ hρ hρ1 (gapPrefixEvent g m)=ENNReal.ofReal (∏j∈Finset.range m,ρ*(1-ρ)^(g j)):=by
  unfold gapPrefixEvent
  rw [patternMass ρ hρ hρ1 _ _ (gapVacant_disjoint g m),gapOccupied_card,gapVacant_card]
  congr 1
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,Finset.prod_pow_eq_pow_sum]
#print axioms gapEndpoint_strictMono
#print axioms gapOccupied_subset
#print axioms gapOccupied_card
#print axioms gapVacant_disjoint
#print axioms gapVacant_card
#print axioms gapPrefixProduct
end
end ASEP1D
