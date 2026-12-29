import ASEPActualPalmWholeSkewFiniteDegreeSum
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualCloudDegreeRestrictionSelf (n:ℕ) (f:GlobalCloudL2) (hf:∀B,B.card≠n→f B=0):
    actualCloudDegreeLpRestriction f n=f:=by
  apply lp.ext;funext B
  change actualCloudDegreeRestriction f n B=f B
  by_cases h:B.card=n
  · simp [actualCloudDegreeRestriction,h]
  · simp [actualCloudDegreeRestriction,h,hf B h]

theorem actualMergedDriftHomogeneous (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (f:GlobalCloudL2)
    (hf:∀B,B.card≠n→f B=0):∀B,B.card≠n→actualPalmMergedOrdinaryDriftCloud ρ v f B=0:=by
  intro B hB
  unfold actualPalmMergedOrdinaryDriftCloud
  rw [Fin.sum_univ_two,lp.coeFn_add]
  simp only [Pi.add_apply,lp.coeFn_smul,Pi.smul_apply]
  have H(j:Fin 2):actualPalmOrdinaryAxisSkewCloud j f B=0:=by
    unfold actualPalmOrdinaryAxisSkewCloud
    rw [lp.coeFn_sub]
    change actualCloudPermutation _ f B-actualCloudPermutation _ f B=0
    rw [actualCloudPermutationHomogeneous _ n f hf B hB,actualCloudPermutationHomogeneous _ n f hf B hB,sub_self]
  rw [H,H];simp

theorem actualMergedDriftOffDiagonal (n k:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (f g:GlobalCloudL2)
    (hf:∀B,B.card≠n→f B=0) (hg:∀B,B.card≠k→g B=0) (hnk:n≠k):
    inner ℂ g (actualPalmMergedOrdinaryDriftCloud ρ v f)=0:=by
  rw [lp.inner_eq_tsum]
  have h:∀B:Finset Site,inner ℂ (g B) (actualPalmMergedOrdinaryDriftCloud ρ v f B)=0:=by
    intro B;by_cases hB:B.card=k
    · rw [actualMergedDriftHomogeneous n ρ v f hf B (by omega),inner_zero_right]
    · rw [hg B hB,inner_zero_left]
  simp_rw [h,tsum_zero]

theorem actualPalmGraphDegreePieceRestricted (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n:ℕ) (f:GlobalCloudL2) (hn:n≤m):
    actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m n f=
    actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n (actualCloudDegreeLpRestriction f n) hn:=by
  rw [actualPalmGraphDegreePiece,dif_pos hn]
  apply Prod.ext
  · exact (actualCloudDegreeRestrictionSelf n (actualCloudDegreeLpRestriction f n) (actualCloudDegreeLpHomogeneous f n)).symm
  · change actualPalmFiniteDegreeGeneratorCLM ρ hρ hρ1 p hp hpos m (actualPalmDegreeAtMostSubmodule m) _ _=_
    congr 1
    apply Subtype.ext
    exact (actualCloudDegreeRestrictionSelf n (actualCloudDegreeLpRestriction f n) (actualCloudDegreeLpHomogeneous f n)).symm

theorem actualPalmNonStripGraphBlockDiagonal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n:ℕ) (hn:n≤m) (f g:GlobalCloudL2):
    actualPalmNonStripGraphPair ρ hρ hρ1 p (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m n g)
      (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m n f)=
      actualPalmSameDegreeNonStripRemainder ρ p n (actualCloudDegreeLpRestriction f n) (actualCloudDegreeLpRestriction g n):=by
  unfold actualPalmNonStripGraphPair
  rw [actualPalmGraphDegreePieceFirst _ _ _ _ _ _ _ _ _ hn,actualPalmGraphDegreePieceFirst _ _ _ _ _ _ _ _ _ hn,
    actualPalmMergedDriftCLM_apply,actualPalmGraphDegreePieceRestricted _ _ _ _ _ _ _ _ _ hn,
    actualPalmGraphDegreePieceRestricted _ _ _ _ _ _ _ _ _ hn]
  rw [actualPalmSameDegreeSkewRemainderGlobalExact ρ hρ hρ1 p hp hpos m n hn _ _
    (actualCloudDegreeLpHomogeneous f n) (actualCloudDegreeLpHomogeneous g n),add_sub_cancel_right]

theorem actualPalmNonStripGraphBlockRaise (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n:ℕ) (hn:n+1≤m) (a:Site) (f g:GlobalCloudL2):
    actualPalmNonStripGraphPair ρ hρ hρ1 p (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m (n+1) g)
      (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m n f)=
      actualPalmAdjacentNonStripForm ρ p a n (actualCloudDegreeLpRestriction f n) (actualCloudDegreeLpRestriction g (n+1)):=by
  unfold actualPalmNonStripGraphPair
  rw [actualPalmGraphDegreePieceFirst _ _ _ _ _ _ _ _ _ hn,actualPalmGraphDegreePieceFirst _ _ _ _ _ _ _ _ _ (by omega),
    actualPalmMergedDriftCLM_apply,actualMergedDriftOffDiagonal n (n+1) ρ _ _ _ (actualCloudDegreeLpHomogeneous f n)
      (actualCloudDegreeLpHomogeneous g (n+1)) (by omega),sub_zero,
    actualPalmGraphDegreePieceRestricted _ _ _ _ _ _ _ _ _ hn,actualPalmGraphDegreePieceRestricted _ _ _ _ _ _ _ _ _ (by omega),
    actualPalmAdjacentSkewRemainderGlobalExact ρ hρ hρ1 p hp hpos m n hn a _ _ (actualCloudDegreeLpHomogeneous f n)
      (actualCloudDegreeLpHomogeneous g (n+1)),add_sub_cancel_right]

#print axioms actualCloudDegreeRestrictionSelf
#print axioms actualMergedDriftHomogeneous
#print axioms actualMergedDriftOffDiagonal
#print axioms actualPalmGraphDegreePieceRestricted
#print axioms actualPalmNonStripGraphBlockDiagonal
#print axioms actualPalmNonStripGraphBlockRaise
end
end ASEPTwoPin
