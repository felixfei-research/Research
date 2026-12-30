import ASEP1DGapPrefixDecode
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
theorem gapPrefix_length_congr (g h:ℕ→ℕ) (m:ℕ) (he:∀i<m,g i=h i):
    gapTotalLength g m=gapTotalLength h m:=by
  unfold gapTotalLength
  exact Finset.sum_congr rfl (fun i hi=>by rw [he i (Finset.mem_range.mp hi)])
theorem gapPrefix_endpoint_congr (g h:ℕ→ℕ) (m i:ℕ) (he:∀j<m,g j=h j) (hi:i<m):
    gapEndpoint g i=gapEndpoint h i:=by
  rw [gapEndpoint_eq,gapEndpoint_eq,gapPrefix_length_congr g h i (fun j hj=>he j (hj.trans hi)),he i hi]
theorem gapPrefix_cover (g:ℕ→ℕ) (m x:ℕ) (hx:x<gapTotalLength g m):
    ∃i<m,gapTotalLength g i≤x ∧ x≤gapEndpoint g i:=by
  induction m with
  | zero=>simp [gapTotalLength] at hx
  | succ m ih=>
    by_cases h:x<gapTotalLength g m
    · obtain ⟨i,hi,hlo,hhi⟩:=ih h
      exact ⟨i,by omega,hlo,hhi⟩
    · refine ⟨m,by omega,by omega,?_⟩
      rw [gapTotalLength_succ] at hx
      rw [gapEndpoint_eq];omega
theorem gapPrefix_encodes (η:ℤ→Bool) (hu:∀k:ℤ,∃x≥k,η x=true) (g:ℕ→ℕ) (m:ℕ)
    (he:∀i<m,rightGapSequence η i=g i):η∈gapPrefixEvent g m:=by
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
    change η (gapEndpoint g i:ℤ)=true
    rw [←gapPrefix_endpoint_congr (rightGapSequence η) g m i he (Finset.mem_range.mp hi)]
    exact gapSequence_endpoint η hu i
  · intro x hx
    obtain ⟨hb,hv⟩:=Finset.mem_sdiff.mp hx
    obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hb
    change η (0+(j:ℤ))=false
    simp only [zero_add]
    obtain ⟨i,hi,hlo,hhi⟩:=gapPrefix_cover g m j (Finset.mem_range.mp hj)
    have hne:j≠gapEndpoint g i:=by
      intro hj
      apply hv
      exact Finset.mem_map.mpr ⟨i,Finset.mem_range.mpr hi,by
        change (gapEndpoint g i:ℤ)=0+(j:ℤ);simp [hj]⟩
    let k:=j-gapTotalLength g i
    have hk:k<rightGapSequence η i:=by
      rw [he i hi]
      rw [gapEndpoint_eq] at hhi hne
      unfold k;omega
    have h:=gapSequence_between η hu i k hk
    rw [scanStart_sum,gapPrefix_length_congr (rightGapSequence η) g i (fun l hl=>he l (hl.trans hi))] at h
    have hj':(gapTotalLength g i:ℤ)+(k:ℤ)=(j:ℤ):=by
      unfold k;omega
    rwa [hj'] at h
theorem gapPrefix_iff (η:ℤ→Bool) (hu:∀k:ℤ,∃x≥k,η x=true) (g:ℕ→ℕ) (m:ℕ):
    η∈gapPrefixEvent g m↔∀i<m,rightGapSequence η i=g i:=
  ⟨gapPrefix_decodes η g m,gapPrefix_encodes η hu g m⟩
theorem actualRightGapPrefixLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (g:ℕ→ℕ) (m:ℕ):
    palmMeasure ρ hρ hρ1 {η|∀i<m,rightGapSequence η i=g i}=
      ENNReal.ofReal (∏j∈Finset.range m,ρ*(1-ρ)^(g j)):=by
  have he:{η|∀i<m,rightGapSequence η i=g i}=ᵐ[palmMeasure ρ hρ hρ1] gapPrefixEvent g m:=by
    filter_upwards [ae_rightOccupied ρ hρ hρ1] with η hη
    exact propext (gapPrefix_iff η hη g m).symm
  rw [measure_congr he,gapPrefixProduct ρ hρ hρ1 g m]
#print axioms gapPrefix_length_congr
#print axioms gapPrefix_endpoint_congr
#print axioms gapPrefix_cover
#print axioms gapPrefix_encodes
#print axioms gapPrefix_iff
#print axioms actualRightGapPrefixLaw
end
end ASEP1D
