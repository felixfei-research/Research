import ASEPActualPalmWholeSkewBlockExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmNonStripGraphBlockLower (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n:ℕ) (hn:n+1≤m) (a:Site) (f g:GlobalCloudL2):
    actualPalmNonStripGraphPair ρ hρ hρ1 p (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m n g)
      (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m (n+1) f)=
      -star (actualPalmAdjacentNonStripForm ρ p a n (actualCloudDegreeLpRestriction g n) (actualCloudDegreeLpRestriction f (n+1))):=by
  unfold actualPalmNonStripGraphPair
  rw [actualPalmGraphDegreePieceFirst _ _ _ _ _ _ _ _ _ (by omega),actualPalmGraphDegreePieceFirst _ _ _ _ _ _ _ _ _ hn,
    actualPalmMergedDriftCLM_apply,actualMergedDriftOffDiagonal (n+1) n ρ _ _ _ (actualCloudDegreeLpHomogeneous f (n+1))
      (actualCloudDegreeLpHomogeneous g n) (by omega),sub_zero,
    actualPalmGraphDegreePieceRestricted _ _ _ _ _ _ _ _ _ (by omega),actualPalmGraphDegreePieceRestricted _ _ _ _ _ _ _ _ _ hn,
    actualPalmAdjacentSkewRemainderGlobalAdjoint ρ hρ hρ1 p hp hpos m n hn a _ _ (actualCloudDegreeLpHomogeneous g n)
      (actualCloudDegreeLpHomogeneous f (n+1)),add_sub_cancel_right]

theorem actualPalmNonStripGraphBlockFar (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n k:ℕ) (hn:n≤m) (hk:k≤m) (f g:GlobalCloudL2)
    (hfar:n+1<k∨k+1<n):
    actualPalmNonStripGraphPair ρ hρ hρ1 p (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m k g)
      (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m n f)=0:=by
  unfold actualPalmNonStripGraphPair
  rw [actualPalmGraphDegreePieceFirst _ _ _ _ _ _ _ _ _ hk,actualPalmGraphDegreePieceFirst _ _ _ _ _ _ _ _ _ hn,
    actualPalmMergedDriftCLM_apply,actualMergedDriftOffDiagonal n k ρ _ _ _ (actualCloudDegreeLpHomogeneous f n)
      (actualCloudDegreeLpHomogeneous g k) (by omega),sub_zero,
    actualStripCyclePairFarDegreeZero ρ hρ.le hρ1.le n k _ _ (actualCloudDegreeLpHomogeneous f n)
      (actualCloudDegreeLpHomogeneous g k) hfar,mul_zero,sub_zero]
  simp only [actualPalmGraphDegreePiece,dif_pos hn,dif_pos hk]
  exact actualPalmHomogeneousSkewFarZero ρ hρ hρ1 p hp hpos m n k f g hn hk hfar

theorem actualPalmNonStripGraphBlockConstant (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n:ℕ) (hn:n≤m) (f g:GlobalCloudL2):
    actualPalmNonStripGraphPair ρ hρ hρ1 p (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m 0 g)
      (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m n f)=0∧
    actualPalmNonStripGraphPair ρ hρ hρ1 p (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m n f)
      (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m 0 g)=0:=by
  let a:=actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m 0 g (Nat.zero_le m)
  let b:=actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n f hn
  have ha:=actualPalmHomogeneousGeneratorPairGraph ρ hρ hρ1 p hp hpos m 0 g (Nat.zero_le m)
  have hb:=actualPalmHomogeneousGeneratorPairGraph ρ hρ hρ1 p hp hpos m n f hn
  have h0:∀B,B.card≠0→a.1 B=0:=actualCloudDegreeLpHomogeneous g 0
  have hN:∀B,B.card≠n→b.1 B=0:=actualCloudDegreeLpHomogeneous f n
  have hs:=actualPalmGraphSkewPairConstantZero ρ hρ hρ1 p hp hpos m a b ha hb h0
  have hs':actualPalmGraphSkewPair b a=0:=by rw [actualPalmGraphSkewPairConj,hs];simp
  have hd:=actualPalmMergedOrdinaryDriftDegreeZero ρ (actualPalmTaggedVelocity p) a.1 h0
  have he:inner ℂ a.1 (actualPalmMergedOrdinaryDriftCloud ρ (actualPalmTaggedVelocity p) b.1)=0:=by
    by_cases h:n=0
    · subst n;rw [actualPalmMergedOrdinaryDriftDegreeZero _ _ _ hN,inner_zero_right]
    · exact actualMergedDriftOffDiagonal n 0 _ _ _ _ hN h0 h
  have ht:=actualStripCyclePairConstantZero ρ hρ.le hρ1.le n a.1 b.1 (fun B hB=>h0 B (by omega)) (fun B hB=>hN B (by omega))
  simp only [actualPalmGraphDegreePiece,dif_pos (Nat.zero_le m),dif_pos hn]
  change actualPalmNonStripGraphPair ρ hρ hρ1 p a b=0 ∧ actualPalmNonStripGraphPair ρ hρ hρ1 p b a=0
  unfold actualPalmNonStripGraphPair
  rw [hs,hs',actualPalmMergedDriftCLM_apply,actualPalmMergedDriftCLM_apply,hd,he,inner_zero_right,ht.1,ht.2]
  simp

#print axioms actualPalmNonStripGraphBlockLower
#print axioms actualPalmNonStripGraphBlockFar
#print axioms actualPalmNonStripGraphBlockConstant
end
end ASEPTwoPin
