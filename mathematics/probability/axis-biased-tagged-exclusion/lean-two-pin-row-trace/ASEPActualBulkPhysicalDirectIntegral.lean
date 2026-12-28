import ASEPActualBulkFourierIntegrability
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualBulkPhysicalPairing (n:ℕ) (v:Site) (f g:Finset Site→ℂ):ℂ:=
  ∑' B:ActualBulkChildPair n v,∑'p:Fin 2→ℤ,star (g (jointShiftCloud p B.val))*
     (f (jointShiftCloud p (B.val.erase v))-f (jointShiftCloud p (B.val.erase (0,0))))

theorem actualBulkPhysicalDirectIntegral (n:ℕ) (hn:0<n) (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v)
    (f g:Finset Site→ℂ) (hf:Summable fun X=>‖f X‖^2) (hg:Summable fun X=>‖g X‖^2)
    (hE:complexExchangeEnergy n f≠⊤):
    actualBulkPhysicalPairing n v f g=∫ z:UnitTorus2,actualBulkFiberPair n v
      (actualReferenceFiberOfSpectrum n hn f hf z) (actualReferenceFiberOfSpectrum (n+1) (by omega) g hg z):=by
  unfold actualBulkPhysicalPairing actualBulkFiberPair
  change (∑' B:ActualBulkChildPair n v,∑' p:Fin 2→ℤ,star (g (jointShiftCloud p B.val))*
    (f (jointShiftCloud p (B.val.erase v))-f (jointShiftCloud p (B.val.erase (0,0)))))=
    ∫ z:UnitTorus2,∑' B:ActualBulkChildPair n v,actualBulkFiberPairTerm n v
      (actualReferenceFiberOfSpectrum n hn f hf z) (actualReferenceFiberOfSpectrum (n+1) (by omega) g hg z) B
  rw [integral_tsum (actualBulkFiberPairTerm_aestronglyMeasurable n hn v hv f g hf hg)
    (actualBulkFiberPairTermIntegralSumFinite n hn v hv hvN f g hf hg hE)]
  apply tsum_congr
  intro B
  exact actualBulkOrbitPairing n hn v hv B f g hf hg

#print axioms actualBulkPhysicalDirectIntegral
end
end ASEPTwoPin
