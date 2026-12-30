import ASEP1DGapSequence
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
theorem gapTotalLength_succ (g:ℕ→ℕ) (i:ℕ):gapTotalLength g (i+1)=gapTotalLength g i+g i+1:=by
  unfold gapTotalLength;rw [Finset.sum_range_succ];omega
theorem gapTotalLength_strictMono (g:ℕ→ℕ):StrictMono (gapTotalLength g):=by
  apply strictMono_nat_of_lt_succ
  intro n;rw [gapTotalLength_succ];omega
theorem gapEndpoint_eq (g:ℕ→ℕ) (i:ℕ):gapEndpoint g i=gapTotalLength g i+g i:=rfl
theorem gapPrefix_occupied (η:ℤ→Bool) (g:ℕ→ℕ) (m i:ℕ) (h:η∈gapPrefixEvent g m) (hi:i<m):
    η (gapEndpoint g i:ℤ)=true:=by
  exact h.1 _ (Finset.mem_map.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩)
theorem gapPrefix_vacant (η:ℤ→Bool) (g:ℕ→ℕ) (m i j:ℕ) (h:η∈gapPrefixEvent g m) (hi:i<m) (hj:j<g i):
    η ((gapTotalLength g i+j:ℕ):ℤ)=false:=by
  apply h.2
  apply Finset.mem_sdiff.mpr
  constructor
  · apply Finset.mem_map.mpr
    refine ⟨gapTotalLength g i+j,Finset.mem_range.mpr ?_,by simp⟩
    have hle:gapTotalLength g (i+1)≤gapTotalLength g m:=(gapTotalLength_strictMono g).monotone (by omega)
    rw [gapTotalLength_succ] at hle;omega
  · intro he
    obtain ⟨k,hk,he⟩:=Finset.mem_map.mp he
    change (gapEndpoint g k:ℤ)=((gapTotalLength g i+j:ℕ):ℤ) at he
    have hk':gapEndpoint g k=gapTotalLength g i+j:=by exact_mod_cast he
    by_cases hki : k < i
    · have hle:gapTotalLength g (k+1)≤gapTotalLength g i:=(gapTotalLength_strictMono g).monotone (by omega)
      rw [gapTotalLength_succ] at hle
      rw [gapEndpoint_eq] at hk';omega
    · have hle:gapEndpoint g i≤gapEndpoint g k:=(gapEndpoint_strictMono g).monotone (by omega)
      rw [gapEndpoint_eq] at hle;omega
theorem gapPrefix_decodes (η:ℤ→Bool) (g:ℕ→ℕ) (m:ℕ) (h:η∈gapPrefixEvent g m):
    ∀i<m,rightGapSequence η i=g i:=by
  have H:∀i≤m,scanStart η i=(gapTotalLength g i:ℤ) := by
    intro i
    induction i with
    | zero=>intro _;simp [scanStart,gapTotalLength]
    | succ i ih=>
      intro hi
      have hi':i<m:=by omega
      have he:=gapPrefix_occupied η g m i h hi'
      have hv:=fun j hj=>gapPrefix_vacant η g m i j h hi' hj
      have hstart:=ih hi'.le
      have hn:hasNext η (scanStart η i):=by
        refine ⟨g i,?_⟩
        rw [hstart];simpa [gapEndpoint_eq] using he
      have hgap:rightGapSequence η i=g i:=by
        apply (nextGap_eq_iff η _ hn _).mpr
        constructor
        · rw [hstart];simpa [gapEndpoint_eq] using he
        · intro j hj;rw [hstart];simpa using hv j hj
      rw [scanStart_succ,hstart,hgap,gapTotalLength_succ]
      push_cast;ring
  intro i hi
  have hstart:=H i hi.le
  have he:=gapPrefix_occupied η g m i h hi
  have hv:=fun j hj=>gapPrefix_vacant η g m i j h hi hj
  have hn:hasNext η (scanStart η i):=by
    refine ⟨g i,?_⟩
    rw [hstart];simpa [gapEndpoint_eq] using he
  apply (nextGap_eq_iff η _ hn _).mpr
  constructor
  · rw [hstart];simpa [gapEndpoint_eq] using he
  · intro j hj;rw [hstart];simpa using hv j hj
#print axioms gapTotalLength_succ
#print axioms gapTotalLength_strictMono
#print axioms gapEndpoint_eq
#print axioms gapPrefix_occupied
#print axioms gapPrefix_vacant
#print axioms gapPrefix_decodes
end
end ASEP1D
