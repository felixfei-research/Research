import ASEPActualPalmTotalShiftLaplacian
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmGradePairSameDegree (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (m:ℕ):
    ActualPalmGradePairBound ρ (actualPalmTaggedVelocity p) (m+1) (m+1)
      (actualPalmSameDegreeNonStripRemainder ρ p (m+1)):=by
  let v:=actualPalmTaggedVelocity p
  let n:=m+1
  let B:=fun j:Fin 2=>fun u g=>actualFlatBulkPreserveDiscrepancy ρ n
    (if j=0 then (1,0) else (0,1)) (if j=0 then horizontalShiftEquiv 1 else tyEquiv) u g
  let P:=fun tag=>actualPhysicalPinnedAnchorForm ρ tag
  have hB (j:Fin 2):ActualPalmGradePairBound ρ v n n (B j):=by
    refine actualPalmGradePairFromEnergy _ _ _ _ _ (4*ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2)*(n:ℝ≥0∞)^2) (by finiteness) ?_
    intro u g hu hg
    unfold B
    exact (actualFlatBulkPreserveDiscrepancyL2 ρ hρ.le hρ1.le n (if j=0 then (1,0) else (0,1)) (if j=0 then horizontalShiftEquiv 1 else tyEquiv)
      (by fin_cases j <;> simp) u g hu hg).trans_eq (by ring)
  have hP (tag:TaggedShiftKind) (htag:tag=.horizontalForward∨tag=.verticalForward):ActualPalmGradePairBound ρ v n n (P tag):=
    actualPalmGradePairFromEnergy _ _ _ _ _ _ (by finiteness) fun u g hu hg=>actualBallisticPinnedAnchorFormPolynomial m ρ tag htag u g hu hg
  have hM:ActualPalmGradePairBound ρ v n n actualMeanConveyorRemainderForm:=
    actualPalmGradePairFromEnergy _ _ _ _ _ _ (by finiteness) fun u g hu hg=>actualMeanConveyorPolynomialPair m u g hu hg
  have hA:=actualPalmGradePairAdd ρ v n n (B 0) (P .horizontalForward) (hB 0) (hP _ (.inl rfl))
  have hB0:=actualPalmGradePairAdd ρ v n n (B 1) (P .verticalForward) (hB 1) (hP _ (.inr rfl))
  have hB1:=actualPalmGradePairAdd ρ v n n _ _ hB0 (actualPalmGradePairScale ρ v n n _ hM (1-(ρ:ℂ)))
  exact actualPalmGradePairAdd _ _ _ _ _ _ (actualPalmGradePairScale _ _ _ _ _ hA ((v 0:ℂ)/2))
    (actualPalmGradePairScale _ _ _ _ _ hB1 ((v 1:ℂ)/2))

def actualPalmAdjacentLocalForm (ρ:ℝ) (p:Fin 4→ℝ) (a:Site) (u g:GlobalCloudL2):ℂ:=
  let c:ℂ:=Real.sqrt (ρ*(1-ρ))
  let v:=actualPalmTaggedVelocity p
  (-(c/(ρ:ℂ))*actualPalmMergedPinPair ρ v a u g-
      c/2*((v 0:ℂ)*actualCylinderCoefficientInner g (actualPalmAxisAnchorOrdinaryDifference a 0 u)+
        (v 1:ℂ)*actualCylinderCoefficientInner g (actualPalmAxisAnchorOrdinaryDifference a 1 u)+
        (v 1:ℂ)*actualCylinderCoefficientInner g (actualPalmVerticalConveyorRaise u))+
      (1/2:ℂ)*((v 0:ℂ)*actualCylinderCoefficientInner g (actualPalmCutRaisingPhysicalCoeff ρ .horizontalForward u)+
        (v 1:ℂ)*actualCylinderCoefficientInner g (actualPalmCutRaisingPhysicalCoeff ρ .verticalForward u)))

theorem actualPalmAdjacentLocalFormExact (ρ:ℝ) (p:Fin 4→ℝ) (a:Site) (n:ℕ) (u g:GlobalCloudL2):
    actualPalmAdjacentNonStripForm ρ p a n u g=
      (Real.sqrt (ρ*(1-ρ)):ℂ)*actualBulkWeightedPair actualPalmBulkForwardSites (actualPalmBulkForwardWeight p) n u g+
      actualPalmAdjacentLocalForm ρ p a u g:=by unfold actualPalmAdjacentNonStripForm actualPalmAdjacentLocalForm;ring

theorem actualPalmGradePairAdjacentLocal (ρ:ℝ) (p:Fin 4→ℝ) (m:ℕ):
    ActualPalmGradePairBound ρ (actualPalmTaggedVelocity p) (m+1) (m+2) (actualPalmAdjacentLocalForm ρ p (0,0)):=by
  let v:=actualPalmTaggedVelocity p
  let n:=m+1
  let k:=m+2
  let c:ℂ:=Real.sqrt (ρ*(1-ρ))
  have hC:=actualPalmGradePairCommon ρ v n (0,0)
  let O:=fun axis (u g:GlobalCloudL2)=>actualCylinderCoefficientInner g (actualPalmAxisAnchorOrdinaryDifference (0,0) axis u)
  have hO0 (a b:Site) (hab:a=b∨neighbor a b) (axis:Fin 2) (rev:Bool):ActualPalmGradePairBound ρ v n k
      (actualOrdinaryPinDeltaPair a b (if rev then Pi.single axis (1:ℤ) else -(Pi.single axis (1:ℤ)))):=by
    rcases hab with rfl|hab
    · refine ⟨0,by simp,?_⟩
      intro u g hu hg
      rw [actualOrdinaryPinDeltaPairSame]
      simp
    · apply actualPalmGradePairFromEnergy _ _ _ _ _ ((2+96*(n:ℝ≥0∞))*(n:ℝ≥0∞)) (by finiteness)
      intro u g hu hg
      let shift:Fin 2→ℤ:=if rev then Pi.single axis 1 else -(Pi.single axis 1)
      have he:∃j:Fin 2,shift=Pi.single j 1∨shift= -(Pi.single j 1):=by
        refine ⟨axis,?_⟩
        cases rev <;> simp [shift]
      exact (actualOrdinaryPinDeltaPairBound n a b hab shift he u g hu hg).trans_eq (by dsimp [n,k];ring)
  have hO (axis:Fin 2):ActualPalmGradePairBound ρ v n k (O axis):=by
    obtain ⟨ha,hb⟩:=actualPalmOrdinaryAnchorNeighbor axis
    let a:=squeezeSite (actualPalmDirection (actualPalmAxisForward axis))
    let b:=squeezeSite (-actualPalmDirection (actualPalmAxisForward axis))
    have h:=actualPalmGradePairSub ρ v n k _ _ (hO0 a (0,0) ha axis true) (hO0 b (0,0) hb axis false)
    obtain ⟨C,hC,h⟩:=h
    refine ⟨C,hC,fun u g hu hg=>?_⟩
    unfold O
    rw [actualPalmAxisOrdinaryRaisePairExact]
    exact h u g hu hg
  let V:=fun (u g:GlobalCloudL2)=>actualCylinderCoefficientInner g (actualPalmVerticalConveyorRaise u)
  have hV:ActualPalmGradePairBound ρ v n k V:=by
    have h (rev:Bool) (b:Site):ActualPalmGradePairBound ρ v n k (actualPalmConveyorRaisePair rev b):=
      actualPalmGradePairFromEnergy _ _ _ _ _ _ (by finiteness) fun u g hu hg=>actualBallisticConveyorPolynomialPair m rev b u g hu hg
    obtain ⟨C,hC,h⟩:=actualPalmGradePairSub ρ v n k _ _ (h false (squeezeSite (0,1))) (h true (squeezeSite (0,-1)))
    refine ⟨C,hC,fun u g hu hg=>?_⟩
    unfold V
    rw [actualPalmVerticalConveyorRaisePairExact]
    exact h u g hu hg
  let J:=fun tag (u g:GlobalCloudL2)=>actualCylinderCoefficientInner g (actualPalmCutRaisingPhysicalCoeff ρ tag u)
  have hJ (tag:TaggedShiftKind) (htag:tag=.horizontalForward∨tag=.verticalForward):ActualPalmGradePairBound ρ v n k (J tag):=by
    have h:ActualPalmGradePairBound ρ v n k (actualPalmCutRaiseForm tag):=
      actualPalmGradePairFromEnergy _ _ _ _ _ _ (by finiteness) fun u g _ hg=>actualBallisticCutPolynomialPair m tag htag u g hg
    obtain ⟨C,hC,h⟩:=actualPalmGradePairScale ρ v n k _ h (-2*c)
    refine ⟨C,hC,fun u g hu hg=>?_⟩
    unfold J
    rw [actualPalmCutRaisingPhysicalForm]
    exact h u g hu hg
  have hOV:=actualPalmGradePairAdd ρ v n k _ _
    (actualPalmGradePairAdd _ _ _ _ _ _ (actualPalmGradePairScale _ _ _ _ _ (hO 0) (v 0:ℂ))
      (actualPalmGradePairScale _ _ _ _ _ (hO 1) (v 1:ℂ))) (actualPalmGradePairScale _ _ _ _ _ hV (v 1:ℂ))
  have hJJ:=actualPalmGradePairAdd ρ v n k _ _ (actualPalmGradePairScale _ _ _ _ _ (hJ _ (.inl rfl)) (v 0:ℂ))
    (actualPalmGradePairScale _ _ _ _ _ (hJ _ (.inr rfl)) (v 1:ℂ))
  have h:=actualPalmGradePairAdd ρ v n k _ _
    (actualPalmGradePairSub _ _ _ _ _ _ (actualPalmGradePairScale _ _ _ _ _ hC (-(c/(ρ:ℂ)))) (actualPalmGradePairScale _ _ _ _ _ hOV (c/2)))
    (actualPalmGradePairScale _ _ _ _ _ hJJ (1/2))
  exact h

#print axioms actualPalmGradePairSameDegree
#print axioms actualPalmAdjacentLocalFormExact
#print axioms actualPalmGradePairAdjacentLocal
end
end ASEPTwoPin
