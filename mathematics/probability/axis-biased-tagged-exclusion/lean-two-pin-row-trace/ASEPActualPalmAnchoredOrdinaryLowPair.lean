import ASEPActualPalmAnchoredPairExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualAnchoredOrdinaryPair (p:Fin 2→ℤ) (a b:Site) (u v:Finset Site→ℂ):ℂ:=
  actualCylinderCoefficientInner v (actualPinCreation b (actualDiagonalCloudDifference p (pinSlice a u)))

theorem actualAnchoredOrdinaryLowPair (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (j:Fin 2) (a b:Site)
    (u v:Finset Site→ℂ) (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2)
    (hU:∀B,B.card≠m+1→u B=0) (hV:∀B,B.card≠m+1→v B=0)
    (heu:complexExchangeEnergy (m+1) u≠⊤) (hev:complexExchangeEnergy (m+1) v≠⊤)
    (p:Fin 2→ℤ) (hp:p=Pi.single j 1 ∨ p=-(Pi.single j 1)):
    let ul:=actualPhysicalBallProjection (m+1) (by omega) δ u hu
    let vl:=actualPhysicalBallProjection (m+1) (by omega) δ v hv
    ENNReal.ofReal (‖actualAnchoredOrdinaryPair p a b ul v‖^2)≤
      4*lowHalfShiftBound m δ u*unrestrictedHalfShiftBound m v ∧
    ENNReal.ofReal (‖actualAnchoredOrdinaryPair p a b u vl‖^2)≤
      4*unrestrictedHalfShiftBound m u*lowHalfShiftBound m δ v:=by
  intro ul vl
  have hul:Summable fun B=>‖ul B‖^2:=actualPhysicalBallL2 (m+1) (by omega) δ u hu
  have hvl:Summable fun B=>‖vl B‖^2:=actualPhysicalBallL2 (m+1) (by omega) δ v hv
  have hUL:∀B,B.card≠m+1→ul B=0:=actualPhysicalBallProjection_homogeneous (m+1) (by omega) δ u hu
  have hVL:∀B,B.card≠m+1→vl B=0:=actualPhysicalBallProjection_homogeneous (m+1) (by omega) δ v hv
  unfold actualAnchoredOrdinaryPair
  rw [actualAnchoredOrdinaryShiftPairExact m p a b ul v hul hv hUL hV,
    actualAnchoredOrdinaryShiftPairExact m p a b u vl hu hvl hU hVL]
  rcases hp with rfl|rfl
  · exact ⟨actualLowAnchoredShiftPairBound m δ hδ hδ1 j a b u v hu hv heu hev,
      actualRightLowAnchoredShiftPairBound m δ hδ hδ1 j a b u v hu hv heu hev⟩
  · exact ⟨actualLowAnchoredReverseShiftPairBound m δ hδ hδ1 j a b u v hu hv heu hev,
      actualRightLowAnchoredReverseShiftPairBound m δ hδ hδ1 j a b u v hu hv heu hev⟩

#print axioms actualAnchoredOrdinaryLowPair
end
end ASEPTwoPin
