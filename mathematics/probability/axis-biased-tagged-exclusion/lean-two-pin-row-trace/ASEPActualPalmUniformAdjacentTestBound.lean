import ASEPActualPalmUniformTestBounds
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4500000

theorem actualPalmUniformAdjacentTestRight (ρ:ℝ) (p:Fin 4→ℝ) (m:ℕ)
    (f:ℕ→GlobalCloudL2) (hf:∀j B,B.card≠m+1→f j B=0)
    (B:ℝ≥0∞) (hB:B≠⊤) (hF:∀j,actualPalmGradeSeminormSq ρ (actualPalmTaggedVelocity p) (m+1) (f j)≤B):
    ActualPalmUniformTestBound (m+2) (fun j u=>actualPalmAdjacentNonStripForm ρ p (0,0) (m+1) (f j) (actualPalmTotalShiftLaplacian u)):=by
  let c:ℂ:=Real.sqrt (ρ*(1-ρ))
  have hE(j:ℕ):complexExchangeEnergy (m+1) (f j)≤B:=(le_self_add).trans (hF j)
  have hb (v:Site) (hv:v∈actualPalmBulkForwardSites):ActualPalmUniformTestBound (m+2)
      (fun j u=>actualBulkPhysicalPairing (m+1) v (f j) (actualPalmTotalShiftLaplacian u)):=
    actualPalmUniformBulkTestRight _ _ (actualPalmBulkForwardNeighbors v hv).1 (actualPalmBulkForwardNeighbors v hv).2 f hf B hB hE
  have hX:=hb (1,0) (by simp [actualPalmBulkForwardSites])
  have hY:=hb (0,1) (by simp [actualPalmBulkForwardSites])
  have hBulk:=actualPalmUniformTestBoundAdd (m+2) _ _ (actualPalmUniformTestBoundScale _ _ hX (actualPalmBulkForwardWeight p (1,0)))
    (actualPalmUniformTestBoundScale _ _ hY (actualPalmBulkForwardWeight p (0,1)))
  have hLoc:=actualPalmUniformGradeTestRight ρ (actualPalmTaggedVelocity p) (m+1) (m+2) _
    (actualPalmGradePairAdjacentLocal ρ p m) f hf B hB hF
  apply actualPalmUniformTestBoundOfEq _ _ _ _ (actualPalmUniformTestBoundAdd _ _ _ (actualPalmUniformTestBoundScale _ _ hBulk c) hLoc)
  intro j u hu
  rw [actualPalmAdjacentLocalFormExact]
  unfold actualBulkWeightedPair actualPalmBulkForwardSites
  rw [Finset.sum_insert (by decide:(1,0)∉({(0,1)}:Finset Site)),Finset.sum_singleton]

theorem actualPalmUniformAdjacentTestLeft (ρ:ℝ) (p:Fin 4→ℝ) (m:ℕ)
    (f:ℕ→GlobalCloudL2) (hf:∀j B,B.card≠m+2→f j B=0)
    (B:ℝ≥0∞) (hB:B≠⊤) (hF:∀j,actualPalmGradeSeminormSq ρ (actualPalmTaggedVelocity p) (m+2) (f j)≤B):
    ActualPalmUniformTestBound (m+1) (fun j u=>actualPalmAdjacentNonStripForm ρ p (0,0) (m+1) (actualPalmTotalShiftLaplacian u) (f j)):=by
  let c:ℂ:=Real.sqrt (ρ*(1-ρ))
  have hE(j:ℕ):complexExchangeEnergy (m+2) (f j)≤B:=(le_self_add).trans (hF j)
  have hb (v:Site) (hv:v∈actualPalmBulkForwardSites):ActualPalmUniformTestBound (m+1)
      (fun j u=>actualBulkPhysicalPairing (m+1) v (actualPalmTotalShiftLaplacian u) (f j)):=
    actualPalmUniformBulkTestLeft _ _ (actualPalmBulkForwardNeighbors v hv).1 (actualPalmBulkForwardNeighbors v hv).2 f hf B hB hE
  have hX:=hb (1,0) (by simp [actualPalmBulkForwardSites])
  have hY:=hb (0,1) (by simp [actualPalmBulkForwardSites])
  have hBulk:=actualPalmUniformTestBoundAdd (m+1) _ _ (actualPalmUniformTestBoundScale _ _ hX (actualPalmBulkForwardWeight p (1,0)))
    (actualPalmUniformTestBoundScale _ _ hY (actualPalmBulkForwardWeight p (0,1)))
  have hLoc:=actualPalmUniformGradeTestLeft ρ (actualPalmTaggedVelocity p) (m+1) (m+2) _
    (actualPalmGradePairAdjacentLocal ρ p m) f hf B hB hF
  apply actualPalmUniformTestBoundOfEq _ _ _ _ (actualPalmUniformTestBoundAdd _ _ _ (actualPalmUniformTestBoundScale _ _ hBulk c) hLoc)
  intro j u hu
  rw [actualPalmAdjacentLocalFormExact]
  unfold actualBulkWeightedPair actualPalmBulkForwardSites
  rw [Finset.sum_insert (by decide:(1,0)∉({(0,1)}:Finset Site)),Finset.sum_singleton]

#print axioms actualPalmUniformAdjacentTestRight
#print axioms actualPalmUniformAdjacentTestLeft
end
end ASEPTwoPin
