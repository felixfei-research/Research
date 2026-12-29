import ASEPActualPalmOrdinaryRaiseLowChild
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualOrdinaryBallSymbol (δ:ℝ):UnitTorus2→ℝ:= (actualMomentumBall δ).indicator (fun _=>1)

theorem actualOrdinaryBallSymbolMeasurable (δ:ℝ):Measurable (actualOrdinaryBallSymbol δ):=
  measurable_const.indicator (actualMomentumBall_measurable δ)

theorem actualOrdinaryBallSymbolBound (δ:ℝ) (z:UnitTorus2):0≤actualOrdinaryBallSymbol δ z∧actualOrdinaryBallSymbol δ z≤1:=by
  by_cases hz:z∈actualMomentumBall δ <;> simp [actualOrdinaryBallSymbol,hz]

theorem actualOrdinaryBallJointCutoff (δ:ℝ) (u:JointOrbitSeq):
    actualJointBallProjection δ u=actualBoundedJointMultiplier (actualOrdinaryBallSymbol δ) (actualOrdinaryBallSymbolMeasurable δ) (actualOrdinaryBallSymbolBound δ) u:=by
  unfold actualJointBallProjection actualBoundedJointMultiplier
  congr 1
  apply Lp.ext
  filter_upwards [ballSpectrum_ae δ (jointMomentumSpectrum u),
    actualBoundedTorusMultiplier_ae _ (actualOrdinaryBallSymbolMeasurable δ) (actualOrdinaryBallSymbolBound δ) (jointMomentumSpectrum u)] with z hz ht
  rw [hz,ht]
  by_cases h:z∈actualMomentumBall δ <;> simp [actualOrdinaryBallSymbol,h]

theorem actualOrdinaryBallPhysicalCutoff (m:ℕ) (hm:0<m) (δ:ℝ) (u:Finset Site→ℂ)
    (hu:Summable fun B=>‖u B‖^2):
    actualPhysicalBallProjection m hm δ u hu=
      actualPhysicalBoundedMultiplier m hm (actualOrdinaryBallSymbol δ) (actualOrdinaryBallSymbolMeasurable δ) (actualOrdinaryBallSymbolBound δ) u hu:=by
  funext B
  unfold actualPhysicalBallProjection actualPhysicalBoundedMultiplier
  by_cases h:B.card=m
  · simp only [dif_pos h]
    rw [actualOrdinaryBallJointCutoff]
  · simp only [dif_neg h]

theorem actualOrdinaryBallLpCutoff (m:ℕ) (hm:0<m) (δ:ℝ) (u:GlobalCloudL2):
    actualFixedBallLp m hm δ u=actualFixedCutoffLp m hm (actualOrdinaryBallSymbol δ)
      (actualOrdinaryBallSymbolMeasurable δ) (actualOrdinaryBallSymbolBound δ) u:=by
  apply lp.ext
  exact actualOrdinaryBallPhysicalCutoff m hm δ u _

theorem actualOrdinaryBallDifferenceCommute (m:ℕ) (hm:0<m) (δ:ℝ) (p:Fin 2→ℤ)
    (u:GlobalCloudL2) (hu:Summable fun B=>‖u B‖^2):
    actualPhysicalBallProjection m hm δ (actualDiagonalCloudDifference p u) (actualDiagonalCloudDifference_l2 p u hu)=
      actualDiagonalCloudDifference p (actualFixedBallLp m hm δ u):=by
  rw [actualOrdinaryBallPhysicalCutoff,actualOrdinaryBallLpCutoff]
  have h:=actualDegreeBoundedCutoffDiagonalDifference m (actualOrdinaryBallSymbol δ)
    (actualOrdinaryBallSymbolMeasurable δ) (actualOrdinaryBallSymbolBound δ) p u hu
  unfold actualDegreeBoundedCutoff at h
  simp only [dif_pos hm] at h
  exact h

#print axioms actualOrdinaryBallPhysicalCutoff
#print axioms actualOrdinaryBallDifferenceCommute
end
end ASEPTwoPin
