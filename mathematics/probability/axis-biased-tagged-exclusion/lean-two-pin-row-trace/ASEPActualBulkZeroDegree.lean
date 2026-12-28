import ASEPActualBulkPhysicalAbsolutePairing
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualBulkZeroDegreeEmpty (v:Site) (hv:v≠(0,0)):IsEmpty (ActualBulkChildPair 0 v):=by
  constructor
  intro B
  have hc: B.val.card=1:=B.property.1
  have hc2:2≤B.val.card:=by
    exact Finset.one_lt_card.mpr ⟨(0,0),B.property.2.1,v,B.property.2.2,Ne.symm hv⟩
  omega

theorem actualBulkPhysicalPairing_zero (v:Site) (hv:v≠(0,0)) (f g:Finset Site→ℂ):
    actualBulkPhysicalPairing 0 v f g=0:=by
  letI:=actualBulkZeroDegreeEmpty v hv
  unfold actualBulkPhysicalPairing
  exact tsum_empty

theorem actualBulkPhysicalAbsolutePairing_zero (v:Site) (hv:v≠(0,0)) (f g:Finset Site→ℂ):
    (∑' b:ActualBulkAbsolutePair 0 v,actualBulkAbsoluteTerm 0 v f g b)=0:=by
  letI:=actualBulkZeroDegreeEmpty v hv
  rw [←(actualBulkAbsolutePairEquiv 0 v).tsum_eq]
  exact tsum_empty

#print axioms actualBulkPhysicalPairing_zero
#print axioms actualBulkPhysicalAbsolutePairing_zero
end
end ASEPTwoPin
