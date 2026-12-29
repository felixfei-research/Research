import ASEPActualPalmClosedFiniteDegreeBinding
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualCloudDegreeRestrictionOtherZero (n k:ℕ) (u:GlobalCloudL2) (hu:∀B,B.card≠n→u B=0) (hkn:k≠n):
    actualCloudDegreeLpRestriction u k=0:=by
  apply lp.ext;funext B
  by_cases h:B.card=k
  · change actualCloudDegreeRestriction u k B=0
    simp [actualCloudDegreeRestriction,h,hu B (by omega)]
  · exact actualCloudDegreeLpHomogeneous _ _ _ h

theorem actualPalmGraphDegreePieceZeroFirst (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n:ℕ) (u:GlobalCloudL2) (h:n≤m)
    (hz:actualCloudDegreeLpRestriction u n=0):
    actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m n u=0:=by
  unfold actualPalmGraphDegreePiece
  rw [dif_pos h]
  let q:=actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n u h
  have hq:q∈(actualPalmDegreeGraph ρ p m).topologicalClosure:=actualPalmHomogeneousGeneratorPairGraph _ _ _ _ _ _ _ _ _ _
  have hq0:q.1=0:=hz
  exact Prod.ext hq0 (actualPalmDegreeGraphSecondUnique ρ hρ hρ1 p hp hpos m q 0 hq (Submodule.zero_mem _) hq0)

theorem actualPalmNonStripPairZeroLeft (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (f:GlobalCloudL2×GlobalCloudL2)
    (hE:actualGlobalReferenceExchangeEnergy f.1≠⊤):
    actualPalmNonStripGraphPair ρ hρ hρ1 p 0 f=0:=by
  unfold actualPalmNonStripGraphPair actualPalmGraphSkewPair
  simp only [Prod.fst_zero,Prod.snd_zero,inner_zero_left,sub_zero,zero_div]
  unfold actualStripCyclePair
  simp

theorem actualTriDiagonalRowSum {R:Type*} [AddCommMonoid R] (m k:ℕ) (hk:0<k) (hm:k+1≤m) (f:ℕ→R)
    (hfar:∀n≤m,(n+1<k∨k+1<n)→f n=0):
    (∑n∈Finset.range (m+1),f n)=f (k-1)+f k+f (k+1):=by
  have h1:(k-1)∈Finset.range (m+1):=Finset.mem_range.mpr (by omega)
  have h2:k∈Finset.range (m+1):=Finset.mem_range.mpr (by omega)
  have h3:k+1∈Finset.range (m+1):=Finset.mem_range.mpr (by omega)
  have hsub:({k-1,k,k+1}:Finset ℕ)⊆Finset.range (m+1):=by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  rw [←Finset.sum_subset hsub]
  · simp [show k-1≠k by omega,show k-1≠k+1 by omega,show k≠k+1 by omega,add_assoc]
  · intro n hn hn'
    apply hfar n (by have :=Finset.mem_range.mp hn;omega)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn'
    omega

theorem actualPalmNonStripHomogeneousTestRowExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m k:ℕ) (hk:0<k) (hm:k+1≤m)
    (g f:GlobalCloudL2×GlobalCloudL2)
    (hg:g∈(actualPalmDegreeGraph ρ p m).topologicalClosure)
    (hf:f∈(actualPalmDegreeGraph ρ p m).topologicalClosure)
    (hG:∀B,B.card≠k→g.1 B=0) (hF:actualDegreeAtMost m f.1):
    let u:=fun n=>actualCloudDegreeLpRestriction f.1 n
    actualPalmNonStripGraphPair ρ hρ hρ1 p g f=
      actualPalmSameDegreeNonStripRemainder ρ p k (u k) g.1+
      (if k=1 then 0 else actualPalmAdjacentNonStripForm ρ p (0,0) (k-1) (u (k-1)) g.1)-
      star (actualPalmAdjacentNonStripForm ρ p (0,0) k g.1 (u (k+1))) :=by
  intro u
  let F:=fun n j=>actualPalmNonStripGraphPair ρ hρ hρ1 p
    (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m n g.1)
    (actualPalmGraphDegreePiece ρ hρ hρ1 p hp hpos m j f.1)
  let G:=fun j=>F k j
  have hGm:actualDegreeAtMost m g.1:=fun B h=>hG B (by omega)
  rw [actualPalmNonStripGraphFiniteDegreeSum ρ hρ hρ1 p hp hpos m _ _ hg hf hGm hF]
  change (∑n∈Finset.range (m+1),∑j∈Finset.range (m+1),F n j)=_
  rw [Finset.sum_eq_single k]
  · change (∑j∈Finset.range (m+1),G j)=_
    rw [actualTriDiagonalRowSum m k hk hm G]
    · have hd:=actualPalmNonStripGraphBlockDiagonal ρ hρ hρ1 p hp hpos m k (by omega) f.1 g.1
      have hl:=actualPalmNonStripGraphBlockLower ρ hρ hρ1 p hp hpos m k hm (0,0) f.1 g.1
      change G k=_ at hd
      change G (k+1)=_ at hl
      rw [actualCloudDegreeRestrictionSelf k g.1 hG] at hd hl
      rw [hd,hl]
      by_cases h:k=1
      · subst k
        have hz: G (1-1)=0:= (actualPalmNonStripGraphBlockConstant ρ hρ hρ1 p hp hpos m 1 (by omega) g.1 f.1).2
        rw [hz,if_pos rfl]
        ring
      · rw [if_neg h]
        have hR:=actualPalmNonStripGraphBlockRaise ρ hρ hρ1 p hp hpos m (k-1) (by omega) (0,0) f.1 g.1
        rw [show k-1+1=k by omega,actualCloudDegreeRestrictionSelf k g.1 hG] at hR
        change G (k-1)=_ at hR
        rw [hR]
        ring
    · intro n hn hfar
      exact actualPalmNonStripGraphBlockFar ρ hρ hρ1 p hp hpos m n k hn (by omega) f.1 g.1 hfar
  · intro n hn hnk
    apply Finset.sum_eq_zero
    intro j hj
    unfold F
    rw [actualPalmGraphDegreePieceZeroFirst ρ hρ hρ1 p hp hpos m n g.1 (by have :=Finset.mem_range.mp hn;omega)
      (actualCloudDegreeRestrictionOtherZero k n _ hG hnk)]
    apply actualPalmNonStripPairZeroLeft
    rw [actualPalmGraphDegreePieceFirst _ _ _ _ _ _ _ _ _ (by have :=Finset.mem_range.mp hj;omega)]
    exact actualPalmGlobalReferenceFiniteDegreeFinite j _ (fun B h=>actualCloudDegreeLpHomogeneous _ _ B (by omega))
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

#print axioms actualCloudDegreeRestrictionOtherZero
#print axioms actualPalmGraphDegreePieceZeroFirst
#print axioms actualPalmNonStripPairZeroLeft
#print axioms actualTriDiagonalRowSum
#print axioms actualPalmNonStripHomogeneousTestRowExact
end
end ASEPTwoPin
