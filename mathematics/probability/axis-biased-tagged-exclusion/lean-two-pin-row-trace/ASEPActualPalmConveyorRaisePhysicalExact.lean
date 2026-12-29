import ASEPActualPalmConveyorRaiseMixed
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

def actualPalmConveyorRaisePair (rev:Bool) (b:Site) (u v:GlobalCloudL2):ℂ:=
  actualCylinderCoefficientInner v (actualPinCreation b (actualVerticalAnchorConveyorDifference rev u))

theorem actualPalmConveyorRaisePairForward (b:Site) (u v:GlobalCloudL2):
    actualPalmConveyorRaisePair false b u v=actualConveyorRaiseMixedPair true 1 b u v:=by
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  have hv:Summable fun B:Finset Site=>‖v B‖^2:=by simpa using (lp.memℓp v).summable (by norm_num)
  unfold actualPalmConveyorRaisePair
  rw [actualPinCreationCoefficientAdjoint b _ _ (actualVerticalAnchorConveyorDifferenceL2 false u hu) hv]
  unfold actualCylinderCoefficientInner actualConveyorRaiseMixedPair
  rw [←tyCloudEquiv.tsum_eq]
  apply tsum_congr;intro B
  change star (pinSlice b v (tyCloud B))*actualVerticalAnchorConveyorDifference false u (tyCloud B)=_
  rw [(actualVerticalAnchorConveyorGeometry u (tyCloud B)).1,tyInvCloud_tyCloud,actualTyCloudVerticalShift]
  rfl

def actualConveyorRaiseTranslate (u:GlobalCloudL2):GlobalCloudL2:=
  actualCloudPermutationLp tyEquiv.symm u

theorem actualConveyorRaiseTranslateVal (u:GlobalCloudL2) (B:Finset Site):
    actualConveyorRaiseTranslate u B=actualDiagonalCloudTranslate (-(Pi.single (1:Fin 2) 1)) u B:=
  (actualVerticalOrdinaryShiftExact u B).2

theorem actualPalmConveyorRaisePairReverse (b:Site) (u v:GlobalCloudL2):
    actualPalmConveyorRaisePair true b u v=actualConveyorRaiseMixedPair false 0 b (actualConveyorRaiseTranslate u) v:=by
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  have hv:Summable fun B:Finset Site=>‖v B‖^2:=by simpa using (lp.memℓp v).summable (by norm_num)
  unfold actualPalmConveyorRaisePair
  rw [actualPinCreationCoefficientAdjoint b _ _ (actualVerticalAnchorConveyorDifferenceL2 true u hu) hv]
  unfold actualCylinderCoefficientInner actualConveyorRaiseMixedPair
  apply tsum_congr;intro B
  rw [(actualVerticalAnchorConveyorGeometry u B).2]
  change star (pinSlice b v B)*(u (tyCloud (successorCloud B))-u (tyCloud B))=
    star (pinSlice b v (verticalShiftCloud 0 B))*(actualConveyorRaiseTranslate u (successorCloud B)-actualConveyorRaiseTranslate u B)
  rw [verticalShiftCloud_zero]
  rfl

theorem actualConveyorRaiseTranslateEnergy (n:ℕ) (u:GlobalCloudL2):
    complexExchangeEnergy n (actualConveyorRaiseTranslate u)=complexExchangeEnergy n u:=by
  have he:(actualConveyorRaiseTranslate u:Finset Site→ℂ)=actualDiagonalCloudTranslate (-(Pi.single (1:Fin 2) 1)) u:=funext (actualConveyorRaiseTranslateVal u)
  rw [he,actualCloudTranslateEnergy]

theorem actualConveyorRaiseTranslateCard (n:ℕ) (u:GlobalCloudL2) (hU:∀B,B.card≠n→u B=0):
    ∀B,B.card≠n→actualConveyorRaiseTranslate u B=0:=by
  intro B hB
  rw [actualConveyorRaiseTranslateVal]
  unfold actualDiagonalCloudTranslate
  exact hU _ (by rwa [jointShiftCloud_card])

theorem actualConveyorRaiseTranslateBall (n:ℕ) (hn:0<n) (δ:ℝ) (u:GlobalCloudL2):
    actualConveyorRaiseTranslate (actualFixedBallLp n hn δ u)=actualFixedBallLp n hn δ (actualConveyorRaiseTranslate u):=by
  apply lp.ext;funext B
  rw [actualConveyorRaiseTranslateVal]
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  have he:(actualConveyorRaiseTranslate u:Finset Site→ℂ)=actualDiagonalCloudTranslate (-(Pi.single (1:Fin 2) 1)) u:=funext (actualConveyorRaiseTranslateVal u)
  have h:=congrFun (actualPhysicalBallTranslate n hn δ (-(Pi.single (1:Fin 2) 1)) u hu) B
  change actualDiagonalCloudTranslate (-(Pi.single (1:Fin 2) 1)) (actualPhysicalBallProjection n hn δ u hu) B=
    actualPhysicalBallProjection n hn δ (actualConveyorRaiseTranslate u) _ B
  have hproj (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2) (hfg:f=g):actualPhysicalBallProjection n hn δ f hf B=actualPhysicalBallProjection n hn δ g hg B:=by subst g;rfl
  exact h.symm.trans (hproj _ _ _ _ he.symm)

#print axioms actualPalmConveyorRaisePairForward
#print axioms actualPalmConveyorRaisePairReverse
#print axioms actualConveyorRaiseTranslateBall
end
end ASEPTwoPin
