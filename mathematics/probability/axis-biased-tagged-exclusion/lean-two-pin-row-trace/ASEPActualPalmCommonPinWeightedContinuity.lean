import ASEPActualPalmCommonPinAdjacentCutoffProduct
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1800000

theorem actualPalmMergedPinFullWeightedBound (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (a:Site)
    (u g:GlobalCloudL2) (hU:∀B,B.card≠n→u B=0) (hG:∀B,B.card≠n+1→g B=0)
    (hE:complexExchangeEnergy (n+1) g≠⊤):
    ENNReal.ofReal (‖actualPalmMergedPinPair ρ v a u g‖^2)≤
      actualCommonLowParentWeight n*actualDegreeDriftLogMass n ρ v u*complexExchangeEnergy (n+1) g:=by
  unfold actualPalmMergedPinPair
  rw [actualPalmCommonPinMergedPair n ρ v a u g hU hG]
  unfold actualCommonPinDriftPair
  have h:=actualCommonPinRadiusPairing n ρ v a (freeTupleSpectrum (actualFreeTupleSeq n u (actualReferenceVecL2 u))) g (actualReferenceVecL2 g) hE
  apply h.trans_eq
  unfold actualCommonLowParentWeight actualDegreeDriftLogMass
  ring

theorem actualDegreeDriftLogMassCutoffContraction (n:ℕ) (hn:0<n) (ρ:ℝ) (v:Fin 2→ℝ)
    (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (u:GlobalCloudL2):
    actualDegreeDriftLogMass n ρ v (actualFixedCutoffLp n hn p hp hb u)≤actualDegreeDriftLogMass n ρ v u:=by
  unfold actualDegreeDriftLogMass
  rw [actualFreeDriftLogMassExact n hn ρ v,actualFreeDriftLogMassExact n hn ρ v]
  apply lintegral_mono_ae
  filter_upwards [actualReferenceFiberMultiplierMassLe n hn p hp hb u (actualReferenceVecL2 u)] with z hz
  exact mul_le_mul_left' hz _

theorem actualPalmMergedPinPairSubLeft (ρ:ℝ) (v:Fin 2→ℝ) (a:Site) (u w g:GlobalCloudL2):
    actualPalmMergedPinPair ρ v a (u-w) g=actualPalmMergedPinPair ρ v a u g-actualPalmMergedPinPair ρ v a w g:=by
  simp_rw [actualPalmMergedPinPairInner,map_sub,inner_sub_right]

theorem actualPalmMergedPinPairSubRight (ρ:ℝ) (v:Fin 2→ℝ) (a:Site) (u g w:GlobalCloudL2):
    actualPalmMergedPinPair ρ v a u (g-w)=actualPalmMergedPinPair ρ v a u g-actualPalmMergedPinPair ρ v a u w:=by
  simp_rw [actualPalmMergedPinPairInner,map_sub,inner_sub_left]

#print axioms actualPalmMergedPinFullWeightedBound
#print axioms actualDegreeDriftLogMassCutoffContraction
#print axioms actualPalmMergedPinPairSubLeft
#print axioms actualPalmMergedPinPairSubRight
end
end ASEPTwoPin
