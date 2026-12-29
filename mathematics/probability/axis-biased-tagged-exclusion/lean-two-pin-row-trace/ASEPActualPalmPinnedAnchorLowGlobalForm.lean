import ASEPActualPalmPinnedAnchorCutoff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualAnchorHalfLowWeight (m:ℕ) (δ:ℝ):ℝ≥0∞:=
  ((m+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (8320*δ*(Real.log (2+((m+1:ℕ):ℝ)/δ^2))^2)*(36000*((m+1:ℕ):ℝ≥0∞))
def actualAnchorHalfHighWeight (m:ℕ):ℝ≥0∞:=
  ((m+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (33280*(Real.log (2+((m+1:ℕ):ℝ)))^2)*(36000*((m+1:ℕ):ℝ≥0∞))
def actualAnchorIncidentWeight (m:ℕ) (δ:ℝ):ℝ≥0∞:=
  ((m+1:ℕ):ℝ≥0∞)*((m+2:ℕ):ℝ≥0∞)*ENNReal.ofReal (15*δ*Real.log (2+((m+2:ℕ):ℝ)/δ))*(36000*((m+2:ℕ):ℝ≥0∞))
def actualPinnedAnchorWeight (ρ:ℝ) (m:ℕ) (δ:ℝ):ℝ≥0∞:=
  ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2)*
    (32*actualAnchorHalfLowWeight (m+1) δ*actualAnchorHalfHighWeight (m+1)+
      8*((m+1:ℕ):ℝ≥0∞)*(ENNReal.ofReal (2*(δ/Real.pi))+16*actualAnchorIncidentWeight m δ)*
       (8*((m+1:ℕ):ℝ≥0∞)))

theorem actualPhysicalPinnedAnchorFormLowInput (ρ:ℝ) (j:TaggedShiftKind) (hj:j=.horizontalForward∨j=.verticalForward)
    (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (u v:GlobalCloudL2)
    (hU:∀B,B.card≠m+2→u B=0) (hV:∀B,B.card≠m+2→v B=0)
    (heu:complexExchangeEnergy (m+2) u≠⊤) (hev:complexExchangeEnergy (m+2) v≠⊤):
    ENNReal.ofReal (‖actualPhysicalPinnedAnchorForm ρ j (actualFixedBallLp (m+2) (by omega) δ u) v‖^2)≤
      actualPinnedAnchorWeight ρ m δ*complexExchangeEnergy (m+2) u*complexExchangeEnergy (m+2) v:=by
  let ul:=actualFixedBallLp (m+2) (by omega) δ u
  have hUL:∀B,B.card≠m+2→ul B=0:=actualFixedBallLpHomogeneous (m+2) (by omega) δ u
  rw [actualPhysicalPinnedAnchorFormExact ρ j (m+2) ul v hUL hV]
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  have hv:Summable fun B:Finset Site=>‖v B‖^2:=by simpa using (lp.memℓp v).summable (by norm_num)
  rcases hj with rfl|rfl
  · change ENNReal.ofReal (‖actualCylinderCoefficientInner v (actualHorizontalAnchorPreserveRemainder ρ ul)‖^2)≤_
    apply (actualHorizontalAnchorPreserveLowPair ρ (m+1) δ hδ hδ1 u v hu hv hU hV heu hev).1.trans
    have he:lowHalfShiftBound (m+1) δ u=actualAnchorHalfLowWeight (m+1) δ*complexExchangeEnergy (m+2) u:=by
      unfold lowHalfShiftBound actualAnchorHalfLowWeight;ring
    have hf:unrestrictedHalfShiftBound (m+1) v=actualAnchorHalfHighWeight (m+1)*complexExchangeEnergy (m+2) v:=by
      unfold unrestrictedHalfShiftBound actualAnchorHalfHighWeight;ring
    rw [he,hf]
    calc
      _= (ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2)*(16*actualAnchorHalfLowWeight (m+1) δ*actualAnchorHalfHighWeight (m+1)))*complexExchangeEnergy (m+2) u*complexExchangeEnergy (m+2) v:=by ring
      _≤_:=by
        unfold actualPinnedAnchorWeight
        apply mul_le_mul_right' (mul_le_mul_right' (mul_le_mul_left' _ _) _) _
        apply le_trans _ le_self_add
        gcongr
        norm_num
  · change ENNReal.ofReal (‖actualCylinderCoefficientInner v (actualVerticalAnchorPreserveRemainder ρ ul)‖^2)≤_
    apply (actualVerticalAnchorPreserveBothLow ρ m δ hδ hδ1 u v hu hv hU hV heu hev).1.trans_eq
    unfold actualPinnedAnchorWeight actualVerticalAnchorLowPairMajorant lowHalfShiftBound unrestrictedHalfShiftBound actualVerticalPinnedLowConveyorBound actualPinnedLowIncidentBound actualAnchorHalfLowWeight actualAnchorHalfHighWeight actualAnchorIncidentWeight
    ring

#print axioms actualPhysicalPinnedAnchorFormLowInput
end
end ASEPTwoPin
