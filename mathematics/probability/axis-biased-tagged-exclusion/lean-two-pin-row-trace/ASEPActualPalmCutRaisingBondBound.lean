import ASEPActualPalmCutRaisingPair
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualBondMarkedEnergyEq (n:ℕ) (f:Finset Site→ℂ) (a b:Site) (h:neighbor a b):
    actualBondEnergy n f a b=∑'B:Finset Site,fullMarkedMass n f ((a,b),B):=by
  unfold actualBondEnergy fullMarkedMass markedNorm
  simp [h]

theorem actualSingleReferenceBondBound (n:ℕ) (f:Finset Site→ℂ) (a b:Site) (h:neighbor a b):
    actualBondEnergy n f a b≤complexExchangeEnergy n f:=by
  rw [actualBondMarkedEnergyEq n f a b h]
  change _≤∑'e:MarkedEdge,fullMarkedMass n f e
  exact ENNReal.tsum_comp_le_tsum_of_injective (f:=fun B:Finset Site=>((a,b),B)) (fun x y he=>congrArg Prod.snd he) _

theorem actualSingleReferenceBondLowBound (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (a b:Site) (h:neighbor a b):
    actualBondEnergy n (actualPhysicalBallProjection n hn δ f hf) a b≤(ENNReal.ofReal (δ/Real.pi))^2*complexExchangeEnergy n f:=by
  rw [actualBondMarkedEnergyEq n _ a b h]
  exact actualFixedBondBallRadialLocalization n hn δ hd0 hd f hf a b

theorem actualPalmCutEndpointBondBound (n:ℕ) (f:Finset Site→ℂ) (j:TaggedShiftKind) (hj:j=.horizontalForward∨j=.verticalForward):
    actualBondEnergy n f (squeezeSite (-actualPalmDirection j)) (squeezeSite (actualPalmDirection j))≤9*complexExchangeEnergy n f:=by
  rcases hj with rfl|rfl
  · have H:=actualSingleReferenceBondBound n f (-1,0) (0,0) (by norm_num [neighbor])
    change actualBondEnergy n f (-1,0) (0,0)≤_
    exact H.trans (by simpa using mul_le_mul_right' (show (1:ℝ≥0∞)≤9 by norm_num) (complexExchangeEnergy n f))
  · change actualBondEnergy n f (0,-1) (0,1)≤_
    have H:=actualBondEnergy_triangle n f (0,-1) (0,0) (0,1) (by decide) (by decide) (by decide)
    apply H.trans
    have h1:=actualSingleReferenceBondBound n f (0,-1) (0,0) (by norm_num [neighbor])
    have h2:=actualSingleReferenceBondBound n f (0,0) (0,1) (by norm_num [neighbor])
    exact (mul_le_mul_left' (add_le_add (mul_le_mul_left' h1 2) h2) 3).trans_eq (by ring)

theorem actualPalmCutEndpointLowBondBound (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (j:TaggedShiftKind) (hj:j=.horizontalForward∨j=.verticalForward):
    actualBondEnergy n (actualPhysicalBallProjection n hn δ f hf) (squeezeSite (-actualPalmDirection j)) (squeezeSite (actualPalmDirection j))≤
      9*((ENNReal.ofReal (δ/Real.pi))^2*complexExchangeEnergy n f):=by
  let F:=actualPhysicalBallProjection n hn δ f hf
  let E:=(ENNReal.ofReal (δ/Real.pi))^2*complexExchangeEnergy n f
  rcases hj with rfl|rfl
  · have H:=actualSingleReferenceBondLowBound n hn δ hd0 hd f hf (-1,0) (0,0) (by norm_num [neighbor])
    change actualBondEnergy n F (-1,0) (0,0)≤9*E
    exact H.trans (by simpa using mul_le_mul_right' (show (1:ℝ≥0∞)≤9 by norm_num) E)
  · change actualBondEnergy n F (0,-1) (0,1)≤9*E
    have H:=actualBondEnergy_triangle n F (0,-1) (0,0) (0,1) (by decide) (by decide) (by decide)
    apply H.trans
    have h1:=actualSingleReferenceBondLowBound n hn δ hd0 hd f hf (0,-1) (0,0) (by norm_num [neighbor])
    have h2:=actualSingleReferenceBondLowBound n hn δ hd0 hd f hf (0,0) (0,1) (by norm_num [neighbor])
    exact (mul_le_mul_left' (add_le_add (mul_le_mul_left' h1 2) h2) 3).trans_eq (by ring)

#print axioms actualPalmCutEndpointBondBound
#print axioms actualPalmCutEndpointLowBondBound
end
end ASEPTwoPin
