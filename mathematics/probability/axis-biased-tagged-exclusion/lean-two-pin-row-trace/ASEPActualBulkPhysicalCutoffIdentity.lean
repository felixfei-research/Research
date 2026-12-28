import ASEPActualBulkIntegralDifference
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 800000

theorem actualBulkPhysicalCutoffIdentity (n:ℕ) (hn:0<n) (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v)
    (p q:UnitTorus2→ℝ) (hp:Measurable p) (hq:Measurable q) (hb:∀z,0≤p z∧p z≤1) (hc:∀z,0≤q z∧q z≤1)
    (f g:Finset Site→ℂ) (hf:Summable fun X=>‖f X‖^2) (hg:Summable fun X=>‖g X‖^2) (hE:complexExchangeEnergy n f≠⊤):
    let F:=actualPhysicalBoundedMultiplier n hn p hp hb f hf
    let G:=actualPhysicalBoundedMultiplier (n+1) (by omega) q hq hc g hg
    actualBulkPhysicalPairing n v f G-actualBulkPhysicalPairing n v F g=
      ∫ z:UnitTorus2,((q z-p z):ℂ)*actualBulkFiberPair n v (actualReferenceFiberOfSpectrum n hn f hf z)
        (actualReferenceFiberOfSpectrum (n+1) (by omega) g hg z):=by
  intro F G
  let hF:=actualPhysicalBoundedMultiplierL2 n hn p hp hb f hf
  let hG:=actualPhysicalBoundedMultiplierL2 (n+1) (by omega) q hq hc g hg
  have hFE:complexExchangeEnergy n F≠⊤:=ne_top_of_le_ne_top hE (actualPhysicalBoundedMultiplierEnergy n hn p hp hb f hf)
  rw [actualBulkPhysicalDirectIntegral n hn v hv hvN f G hf hG hE,actualBulkPhysicalDirectIntegral n hn v hv hvN F g hF hg hFE]
  let P:=fun B:ActualBulkChildPair n v=>fun z=>actualBulkFiberPairTerm n v (actualReferenceFiberOfSpectrum n hn f hf z) (actualReferenceFiberOfSpectrum (n+1) (by omega) G hG z) B
  let Q:=fun B:ActualBulkChildPair n v=>fun z=>actualBulkFiberPairTerm n v (actualReferenceFiberOfSpectrum n hn F hF z) (actualReferenceFiberOfSpectrum (n+1) (by omega) g hg z) B
  change (∫ z:UnitTorus2,∑'B,P B z)-(∫z:UnitTorus2,∑'B,Q B z)=_
  rw [actualIntegralCountableDifference P Q
    (actualBulkFiberPairTerm_aestronglyMeasurable n hn v hv f G hf hG)
    (actualBulkFiberPairTerm_aestronglyMeasurable n hn v hv F g hF hg)
    (actualBulkFiberPairTermIntegralSumFinite n hn v hv hvN f G hf hG hE)
    (actualBulkFiberPairTermIntegralSumFinite n hn v hv hvN F g hF hg hFE)]
  apply integral_congr_ae
  filter_upwards [actualReferenceBoundedFiberScalar n hn p hp hb f hf,actualReferenceBoundedFiberScalar (n+1) (by omega) q hq hc g hg] with z hzF hzG
  change actualBulkFiberPair n v (actualReferenceFiberOfSpectrum n hn f hf z) (actualReferenceFiberOfSpectrum (n+1) (by omega) G hG z)-
    actualBulkFiberPair n v (actualReferenceFiberOfSpectrum n hn F hF z) (actualReferenceFiberOfSpectrum (n+1) (by omega) g hg z)=_
  have heF:actualReferenceFiberOfSpectrum n hn F hF z=(fun B=>(p z:ℂ)*actualReferenceFiberOfSpectrum n hn f hf z B):=funext hzF
  have heG:actualReferenceFiberOfSpectrum (n+1) (by omega) G hG z=(fun B=>(q z:ℂ)*actualReferenceFiberOfSpectrum (n+1) (by omega) g hg z B):=funext hzG
  rw [heF,heG,actualBulkFiberPair_realScale_right,actualBulkFiberPair_realScale_left]
  ring

#print axioms actualBulkPhysicalCutoffIdentity
end
end ASEPTwoPin
