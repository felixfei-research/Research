import ASEPActualPalmCutRaisingBondBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualPalmCutRaiseForm (j:TaggedShiftKind) (f g:GlobalCloudL2):ℂ:=
  actualCylinderCoefficientInner g (actualCutRaisingCoeff (squeezeSite (-actualPalmDirection j)) (squeezeSite (actualPalmDirection j)) f)

def actualPalmCutTraceWeight (m:ℕ):ℝ≥0∞:=12*((m+1:ℕ):ℝ≥0∞)

def actualPalmCutTraceLowWeight (m:ℕ) (δ:ℝ):ℝ≥0∞:=
  ((m+1:ℕ):ℝ≥0∞)*((m+2:ℕ):ℝ≥0∞)*ENNReal.ofReal (15*δ*Real.log (2+((m+2:ℕ):ℝ)/δ))*(36000*((m+2:ℕ):ℝ≥0∞))

theorem actualPalmCutRaisingBound (m:ℕ) (j:TaggedShiftKind) (hj:j=.horizontalForward∨j=.verticalForward)
    (f g:GlobalCloudL2) (hG:∀B,B.card≠m+2→g B=0)
    (hf:complexExchangeEnergy (m+1) f≠⊤) (hg:complexExchangeEnergy (m+2) g≠⊤):
    ENNReal.ofReal (‖actualPalmCutRaiseForm j f g‖^2)≤
      (actualPalmCutTraceWeight m*complexExchangeEnergy (m+2) g)*(9*complexExchangeEnergy (m+1) f):=by
  let a:=squeezeSite (-actualPalmDirection j)
  let b:=squeezeSite (actualPalmDirection j)
  have hab:a≠b:=actualPalmPinEndpointsDistinct j
  have hF:=actualPalmCutEndpointBondBound (m+1) f j hj
  have hL:Summable fun B:Finset Site=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num)
  have hM:=actualComplexTwoPinL2 (m+2) g hG hL a b hab
  have hM':complexPinMass (m+2) g a b≤actualPalmCutTraceWeight m*complexExchangeEnergy (m+2) g:=by
    simpa [actualPalmCutTraceWeight] using hM
  have hMfin:complexPinMass (m+2) g a b≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by unfold actualPalmCutTraceWeight;finiteness) hg) hM'
  have hFfin:actualBondEnergy (m+1) f a b≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hf) hF
  exact (actualCutRaisingPairBound (m+1) a b hab f g hG hFfin hMfin).trans (mul_le_mul' hM' hF)

theorem actualPalmCutRaisingLowParentBound (m:ℕ) (j:TaggedShiftKind) (hj:j=.horizontalForward∨j=.verticalForward)
    (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (f g:GlobalCloudL2) (hG:∀B,B.card≠m+2→g B=0)
    (hf:complexExchangeEnergy (m+1) f≠⊤) (hg:complexExchangeEnergy (m+2) g≠⊤):
    ENNReal.ofReal (‖actualPalmCutRaiseForm j (actualFixedBallLp (m+1) (by omega) δ f) g‖^2)≤
      (actualPalmCutTraceWeight m*complexExchangeEnergy (m+2) g)*(9*((ENNReal.ofReal (δ/Real.pi))^2*complexExchangeEnergy (m+1) f)):=by
  let a:=squeezeSite (-actualPalmDirection j)
  let b:=squeezeSite (actualPalmDirection j)
  let F:=actualFixedBallLp (m+1) (by omega) δ f
  have hab:a≠b:=actualPalmPinEndpointsDistinct j
  have hF:=actualPalmCutEndpointLowBondBound (m+1) (by omega) δ hδ.le (by linarith [Real.two_le_pi]) f (by simpa using (lp.memℓp f).summable (by norm_num)) j hj
  have hL:Summable fun B:Finset Site=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num)
  have hM:=actualComplexTwoPinL2 (m+2) g hG hL a b hab
  have hM':complexPinMass (m+2) g a b≤actualPalmCutTraceWeight m*complexExchangeEnergy (m+2) g:=by simpa [actualPalmCutTraceWeight] using hM
  have hMfin:complexPinMass (m+2) g a b≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by unfold actualPalmCutTraceWeight;finiteness) hg) hM'
  have hFfin:actualBondEnergy (m+1) F a b≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) (ENNReal.mul_ne_top (by finiteness) hf)) hF
  exact (actualCutRaisingPairBound (m+1) a b hab F g hG hFfin hMfin).trans (mul_le_mul' hM' hF)

theorem actualPalmCutRaisingLowChildBound (m:ℕ) (j:TaggedShiftKind) (hj:j=.horizontalForward∨j=.verticalForward)
    (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (f g:GlobalCloudL2)
    (hf:complexExchangeEnergy (m+1) f≠⊤) (hg:complexExchangeEnergy (m+2) g≠⊤):
    ENNReal.ofReal (‖actualPalmCutRaiseForm j f (actualFixedBallLp (m+2) (by omega) δ g)‖^2)≤
      (actualPalmCutTraceLowWeight m δ*complexExchangeEnergy (m+2) g)*(9*complexExchangeEnergy (m+1) f):=by
  let a:=squeezeSite (-actualPalmDirection j)
  let b:=squeezeSite (actualPalmDirection j)
  let G:=actualFixedBallLp (m+2) (by omega) δ g
  have hab:a≠b:=actualPalmPinEndpointsDistinct j
  have hF:=actualPalmCutEndpointBondBound (m+1) f j hj
  have hL:Summable fun B:Finset Site=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num)
  have hM:=actualLowTwoPinAnchoredTrace m δ hδ hδ1 a b hab g hL hg
  have hM':complexPinMass (m+2) G a b≤actualPalmCutTraceLowWeight m δ*complexExchangeEnergy (m+2) g:=by exact hM.trans_eq (by unfold actualPalmCutTraceLowWeight;ring)
  have hMfin:complexPinMass (m+2) G a b≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by unfold actualPalmCutTraceLowWeight;finiteness) hg) hM'
  have hFfin:actualBondEnergy (m+1) f a b≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hf) hF
  exact (actualCutRaisingPairBound (m+1) a b hab f G (actualFixedBallLpHomogeneous (m+2) (by omega) δ g) hFfin hMfin).trans (mul_le_mul' hM' hF)

#print axioms actualPalmCutRaisingBound
#print axioms actualPalmCutRaisingLowParentBound
#print axioms actualPalmCutRaisingLowChildBound
end
end ASEPTwoPin
