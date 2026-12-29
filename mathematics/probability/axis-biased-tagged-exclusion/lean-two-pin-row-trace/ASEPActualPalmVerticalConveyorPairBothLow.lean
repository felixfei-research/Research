import ASEPActualPalmVerticalConveyorPairExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualVerticalPinnedConveyorPairAdjoint (a b:Site) (u v:Finset Site→ℂ)
    (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2):
    actualVerticalPinnedConveyorPair false a b u v=star (actualVerticalPinnedConveyorPair true b a v u):=by
  let U:GlobalCloudL2:=⟨pinSlice a u,memℓp_gen (by simpa using pinSlice_l2 u a hu)⟩
  let V:GlobalCloudL2:=⟨pinSlice b v,memℓp_gen (by simpa using pinSlice_l2 v b hv)⟩
  let e:=actualPalmSiteEquiv .verticalForward
  unfold actualVerticalPinnedConveyorPair
  rw [actualPinCreationCoefficientAdjoint b _ _ (actualVerticalAnchorConveyorDifferenceL2 false _ (pinSlice_l2 u a hu)) hv,
    actualPinCreationCoefficientAdjoint a _ _ (actualVerticalAnchorConveyorDifferenceL2 true _ (pinSlice_l2 v b hv)) hu]
  change actualCylinderCoefficientInner V (fun B=>actualCloudPermutation e U B-actualCloudPermutation tyEquiv U B)=
    star (actualCylinderCoefficientInner U (fun B=>actualCloudPermutation e.symm V B-actualCloudPermutation tyEquiv.symm V B))
  have h1:(fun B=>actualCloudPermutation e U B-actualCloudPermutation tyEquiv U B)=
      (actualCloudPermutationLp e U-actualCloudPermutationLp tyEquiv U:GlobalCloudL2):=rfl
  have h2:(fun B=>actualCloudPermutation e.symm V B-actualCloudPermutation tyEquiv.symm V B)=
      (actualCloudPermutationLp e.symm V-actualCloudPermutationLp tyEquiv.symm V:GlobalCloudL2):=rfl
  rw [h1,h2,←actualGlobalCloudInnerExact,←actualGlobalCloudInnerExact,←inner_conj_symm,
    inner_sub_right,inner_sub_left,actualCloudPermutationLpAdjoint,actualCloudPermutationLpAdjoint]
  simp only [Equiv.symm_symm]
  rfl

def actualVerticalPinnedLowConveyorBound (m:ℕ) (δ:ℝ) (u v:Finset Site→ℂ):ℝ≥0∞:=
  (((m+1:ℕ):ℝ≥0∞)*(ENNReal.ofReal (2*(δ/Real.pi))*complexExchangeEnergy (m+2) u+
        16*actualPinnedLowIncidentBound m δ u))*
      (8*((m+1:ℕ):ℝ≥0∞)*complexExchangeEnergy (m+2) v)

theorem actualVerticalPinnedConveyorPairLowInput (rev:Bool) (m:ℕ) (a b:Site) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
    (u v:Finset Site→ℂ) (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2)
    (hV:∀B,B.card≠m+2→v B=0) (heu:complexExchangeEnergy (m+2) u≠⊤):
    let ul:=actualPhysicalBallProjection (m+2) (by omega) δ u hu
    ENNReal.ofReal (‖actualVerticalPinnedConveyorPair rev a b ul v‖^2)≤actualVerticalPinnedLowConveyorBound m δ u v:=by
  intro ul
  have hul:=actualPhysicalBallL2 (m+2) (by omega) δ u hu
  cases rev
  · rw [actualVerticalPinnedConveyorPairForward a b ul v hul hv]
    exact actualMixedConveyorPinnedPairLowInput true m 1 a b δ hδ hδ1 u v hu hv hV heu
  · rw [actualVerticalPinnedConveyorPairReverse a b ul v hul hv]
    let p:Fin 2→ℤ:= -(Pi.single 1 1)
    let U:=actualDiagonalCloudTranslate p u
    have hU:=actualDiagonalCloudTranslate_l2 p u hu
    have he:complexExchangeEnergy (m+2) U=complexExchangeEnergy (m+2) u:=actualCloudTranslateEnergy (m+2) p u
    change ENNReal.ofReal (‖actualMixedConveyorPinnedPair false 0 (tyEquiv.symm a) b (actualDiagonalCloudTranslate p ul) v‖^2)≤_
    rw [←actualPhysicalBallTranslate (m+2) (by omega) δ p u hu]
    have H:=actualMixedConveyorPinnedPairLowInput false m 0 (tyEquiv.symm a) b δ hδ hδ1 U v hU hv hV (by rwa [he])
    unfold actualVerticalPinnedLowConveyorBound actualPinnedLowIncidentBound
    unfold actualPinnedLowIncidentBound at H
    rwa [he] at H

theorem actualVerticalPinnedConveyorBothLow (rev:Bool) (m:ℕ) (a b:Site) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
    (u v:Finset Site→ℂ) (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2)
    (hU:∀B,B.card≠m+2→u B=0) (hV:∀B,B.card≠m+2→v B=0)
    (heu:complexExchangeEnergy (m+2) u≠⊤) (hev:complexExchangeEnergy (m+2) v≠⊤):
    let ul:=actualPhysicalBallProjection (m+2) (by omega) δ u hu
    let vl:=actualPhysicalBallProjection (m+2) (by omega) δ v hv
    ENNReal.ofReal (‖actualVerticalPinnedConveyorPair rev a b ul v‖^2)≤actualVerticalPinnedLowConveyorBound m δ u v ∧
    ENNReal.ofReal (‖actualVerticalPinnedConveyorPair rev a b u vl‖^2)≤actualVerticalPinnedLowConveyorBound m δ v u:=by
  intro ul vl
  have hvl:=actualPhysicalBallL2 (m+2) (by omega) δ v hv
  refine ⟨actualVerticalPinnedConveyorPairLowInput rev m a b δ hδ hδ1 u v hu hv hV heu,?_⟩
  cases rev
  · rw [actualVerticalPinnedConveyorPairAdjoint a b u vl hu hvl,norm_star]
    exact actualVerticalPinnedConveyorPairLowInput true m b a δ hδ hδ1 v u hv hu hU hev
  · have h:=actualVerticalPinnedConveyorPairAdjoint b a vl u hvl hu
    rw [←norm_star (actualVerticalPinnedConveyorPair true a b u vl),←h]
    exact actualVerticalPinnedConveyorPairLowInput false m b a δ hδ hδ1 v u hv hu hU hev

#print axioms actualVerticalPinnedConveyorBothLow
end
end ASEPTwoPin
