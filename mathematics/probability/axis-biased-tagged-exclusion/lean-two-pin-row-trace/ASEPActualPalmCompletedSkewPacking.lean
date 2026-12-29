import ASEPActualPalmSameDegreeCompletedUniformSquaredCutoff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmAdjacentNonStripRaiseExact (ρ:ℝ) (hρ:0<ρ) (p:Fin 4→ℝ) (n:ℕ) (u v:GlobalCloudL2)
    (hU:∀B,B.card≠n→u B=0) (hV:∀B,B.card≠n+1→v B=0):
    actualPalmNonStripRaisingPair ρ p u v=(2*(ρ:ℂ))*actualPalmAdjacentNonStripForm ρ p (0,0) n u v:=by
  unfold actualPalmNonStripRaisingPair
  rw [actualPalmFullRemovedRaisingPair ρ p (0,0) n u v hU hV,
    actualBulkPureRaisingWeightedPairExact ρ _ _ n u v actualPalmBulkForwardNeighbors hU hV (actualReferenceVecL2 v) (actualPalmReferenceEnergyFinite n u)]
  unfold actualPalmAdjacentNonStripForm
  have hρc:(ρ:ℂ)≠0:=by exact_mod_cast hρ.ne'
  push_cast
  field_simp
  <;> ring

theorem actualPackedCutoffLpDegreeRestriction (p:ℕ→UnitTorus2→ℝ) (hp:∀n,Measurable (p n)) (hb:∀n z,0≤p n z∧p n z≤1)
    (u:GlobalCloudL2) (n:ℕ):
    actualCloudDegreeLpRestriction (actualPackedCutoffLp p hp hb u) n=
      actualDegreeCutoffPack n (p n) (hp n) (hb n) (actualCloudDegreeLpRestriction u n):=by
  apply lp.ext;funext B
  by_cases h:B.card=n
  · change actualCloudDegreeRestriction (actualPackedCutoffLp p hp hb u) n B=_
    simp only [actualCloudDegreeRestriction,h,if_true]
    rw [actualPackedCutoffLpCoe]
    subst n
    change actualDegreeBoundedCutoff B.card (p B.card) (hp _) (hb _) u (actualReferenceVecL2 u) B=
      actualDegreeBoundedCutoff B.card (p B.card) (hp _) (hb _) (actualCloudDegreeLpRestriction u B.card) (actualReferenceVecL2 _) B
    exact actualDegreeCutoffAgree _ _ _ _ _ _ _ _ (fun A hA=>by change u A=actualCloudDegreeRestriction u B.card A;simp [actualCloudDegreeRestriction,hA]) B rfl
  · rw [actualCloudDegreeLpHomogeneous _ _ _ h]
    symm
    change actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (actualCloudDegreeLpRestriction u n) _ B=0
    exact actualDegreeBoundedCutoffHomogeneous _ _ _ _ _ _ (actualCloudDegreeLpHomogeneous _ _) B h

theorem actualPackedCutoffLpDegreeAtMost (p:ℕ→UnitTorus2→ℝ) (hp:∀n,Measurable (p n)) (hb:∀n z,0≤p n z∧p n z≤1)
    (u:GlobalCloudL2) (m:ℕ) (hU:actualDegreeAtMost m u):actualDegreeAtMost m (actualPackedCutoffLp p hp hb u):=by
  intro B hB
  have hZ:actualCloudDegreeLpRestriction u B.card=0:=by
    apply lp.ext;funext A
    by_cases hA:A.card=B.card
    · change actualCloudDegreeRestriction u B.card A=0
      simp [actualCloudDegreeRestriction,hA,hU A (by omega)]
    · exact actualCloudDegreeLpHomogeneous _ _ _ hA
  have hh:=congrArg (fun u:GlobalCloudL2=>u B) (actualPackedCutoffLpDegreeRestriction p hp hb u B.card)
  rw [hZ] at hh
  change actualCloudDegreeRestriction (actualPackedCutoffLp p hp hb u) B.card B=_
    at hh
  simp only [actualCloudDegreeRestriction,if_true] at hh
  rw [hh]
  by_cases h:B.card=0
  · rw [h,actualDegreeCutoffPackZero];rfl
  · rw [actualDegreeCutoffPackPos _ (by omega)]
    have h0:=actualFixedCutoffLpSub B.card (by omega) (p B.card) (hp _) (hb _) u u
    rw [sub_self,sub_self] at h0
    rw [h0];rfl

#print axioms actualPalmAdjacentNonStripRaiseExact
#print axioms actualPackedCutoffLpDegreeRestriction
#print axioms actualPackedCutoffLpDegreeAtMost
end
end ASEPTwoPin
