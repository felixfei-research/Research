import ASEPActualFixedBondBall
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem actualBall_horizontalBand (δ:ℝ) (z:UnitTorus2) (hz:z∈actualMomentumBall δ):
    unitToMomentum (z 0)∈momentumBand δ:=by
  obtain ⟨q,hq,rfl⟩:=hz
  exact ⟨q.1,hq.1.1,by unfold realToUnitTorus;simp⟩

theorem actualBall_area_bound (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi):
    volume (actualMomentumBall δ)≤(ENNReal.ofReal (δ/Real.pi))^2:=by
  let I:Set UnitAddCircle:=unitToMomentum ⁻¹' momentumBand δ
  have hI:MeasurableSet I:=unitToMomentum.measurable (momentumBand_measurable δ)
  have hIvol:(volume:Measure UnitAddCircle) I=ENNReal.ofReal (δ/Real.pi):=by
    have hv:=actualUnitScaleMPUnit.measure_preimage (momentumBand_measurable δ).nullMeasurableSet
    change (volume:Measure UnitAddCircle) I=AddCircle.haarAddCircle (momentumBand δ) at hv
    rw [hv,←momentumBand_haar δ hd0 hd]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hsub:actualMomentumBall δ⊆torusPair ⁻¹' (I×ˢ I):=by
    intro z hz
    change unitToMomentum (z 0)∈momentumBand δ ∧ unitToMomentum (z 1)∈momentumBand δ
    exact ⟨actualBall_horizontalBand δ z hz,actualBall_verticalBand δ z hz⟩
  apply (measure_mono hsub).trans
  rw [torusPair_measurePreserving.measure_preimage (hI.prod hI).nullMeasurableSet,Measure.prod_prod,hIvol,pow_two]

theorem actualFixedBondBallRadialLocalization (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (a b:Site):
    (∑' B:Finset Site,fullMarkedMass n (actualPhysicalBallProjection n hn δ g hg) ((a,b),B))≤
      (ENNReal.ofReal (δ/Real.pi))^2*complexExchangeEnergy n g:=
  (actualFixedBondBallLocalization n hn δ g hg a b).trans (mul_le_mul_right' (actualBall_area_bound δ hd0 hd) _)

#print axioms actualBall_area_bound
#print axioms actualFixedBondBallRadialLocalization
end
end ASEPTwoPin
