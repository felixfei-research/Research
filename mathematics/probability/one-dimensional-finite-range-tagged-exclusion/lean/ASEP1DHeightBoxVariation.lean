import ASEP1DHeightBoxMass
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
theorem heightBoxWeight_partialMass (N:ℕ) (hN:0<N) (y:ℝ) (V:Finset ℤ):
    ∑ k∈V,heightBoxWeight N y k≤1 := by
  let U:=V∪Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))
  have hU:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆U:=Finset.subset_union_right
  rw [←heightBoxWeight_mass N hN y U hU]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun i _ _=>heightBoxWeight_nonneg N y i)
theorem heightBoxWeight_adjacentIdentity (N:ℕ) (y:ℝ) (k:ℤ):
    heightBoxWeight N y k-heightBoxWeight N y (k+1)=
      (heightBoxWeight 1 (y+N-1) k-heightBoxWeight 1 (y-1) k)/N := by
  unfold heightBoxWeight
  push_cast
  have e1:y+↑N-1+1-(k:ℝ)=y+↑N-k:=by ring
  have e2:y+↑N-((k:ℝ)+1)=y+↑N-1-k:=by ring
  have e3:y-1+1-(k:ℝ)=y-k:=by ring
  have e4:y-((k:ℝ)+1)=y-1-k:=by ring
  rw [e1,e2,e3,e4]
  simp
  ring
theorem heightBoxWeight_adjacentVariation (N:ℕ) (hN:0<N) (y:ℝ) (V:Finset ℤ):
    ∑ k∈V,|heightBoxWeight N y k-heightBoxWeight N y (k+1)|≤2/(N:ℝ) := by
  calc
    _ ≤ ∑k∈V,(heightBoxWeight 1 (y+N-1) k+heightBoxWeight 1 (y-1) k)/N:=by
      apply Finset.sum_le_sum
      intro k hk
      rw [heightBoxWeight_adjacentIdentity,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hh:=abs_sub (heightBoxWeight 1 (y+N-1) k) (heightBoxWeight 1 (y-1) k)
      rwa [abs_of_nonneg (heightBoxWeight_nonneg 1 (y+N-1) k),abs_of_nonneg (heightBoxWeight_nonneg 1 (y-1) k)] at hh
    _ = ((∑k∈V,heightBoxWeight 1 (y+N-1) k)+(∑k∈V,heightBoxWeight 1 (y-1) k))/N:=by
      rw [←Finset.sum_div,Finset.sum_add_distrib]
    _ ≤ _:=by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      linarith [heightBoxWeight_partialMass 1 (by decide) (y+N-1) V,heightBoxWeight_partialMass 1 (by decide) (y-1) V]
theorem heightClip_lipschitz : LipschitzWith 1 heightClip := by
  unfold heightClip
  simpa using (LipschitzWith.const (1:ℝ)).min
    ((LipschitzWith.const (0:ℝ)).max LipschitzWith.id)
theorem heightClip_absSub (x y:ℝ) : |heightClip x-heightClip y|≤|x-y| := by
  have h:=heightClip_lipschitz.dist_le_mul x y
  simpa [Real.dist_eq] using h
theorem heightBoxWeight_timeLipschitz (N:ℕ) (y y':ℝ) (k:ℤ):
    |heightBoxWeight N y k-heightBoxWeight N y' k|≤2*|y-y'|/N := by
  unfold heightBoxWeight
  rw [←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h1:=heightClip_absSub (y+N-k) (y'+N-k)
  have h2:=heightClip_absSub (y-k) (y'-k)
  have e1:y+↑N-(k:ℝ)-(y'+↑N-k)=y-y':=by ring
  have e2:y-(k:ℝ)-(y'-k)=y-y':=by ring
  rw [e1] at h1;rw [e2] at h2
  have hh:=abs_sub (heightClip (y+N-k)-heightClip (y'+N-k)) (heightClip (y-k)-heightClip (y'-k))
  have hsum: |heightClip (y+N-k)-heightClip (y'+N-k)|+|heightClip (y-k)-heightClip (y'-k)|≤2*|y-y'|:=by linarith
  have hreal:=hh.trans hsum
  convert hreal using 1 <;> ring_nf
#print axioms heightBoxWeight_partialMass
#print axioms heightBoxWeight_adjacentIdentity
#print axioms heightBoxWeight_adjacentVariation
#print axioms heightBoxWeight_timeLipschitz
end
end ASEP1D
