import ASEPActualBulkZeroDegree
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualBulkOccupancy (b:Bool):ℝ:=if b then 1 else 0
def actualBulkCentered (ρ s:ℝ) (b:Bool):ℝ:=(actualBulkOccupancy b-ρ)/s

theorem actualBulkCenteredDirectedExpansion (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (a b:Bool):
    actualBulkOccupancy a*(1-actualBulkOccupancy b)*(actualBulkCentered ρ s b-actualBulkCentered ρ s a)=
      -s-(1-ρ)*actualBulkCentered ρ s a+ρ*actualBulkCentered ρ s b+
      s*actualBulkCentered ρ s a*actualBulkCentered ρ s b:=by
  have hs0:s≠0:=ne_of_gt hs
  cases a <;> cases b <;> simp [actualBulkOccupancy,actualBulkCentered] <;> field_simp <;> nlinarith

theorem actualBulkCenteredReverseExpansion (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (a b:Bool):
    actualBulkOccupancy b*(1-actualBulkOccupancy a)*(actualBulkCentered ρ s b-actualBulkCentered ρ s a)=
      s+(1-ρ)*actualBulkCentered ρ s b-ρ*actualBulkCentered ρ s a-
      s*actualBulkCentered ρ s a*actualBulkCentered ρ s b:=by
  have h:=actualBulkCenteredDirectedExpansion ρ s hs hχ b a
  linarith

theorem actualBulkCenteredBondExpansion (ρ s p q fA fB:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (a b:Bool):
    (p*actualBulkOccupancy a*(1-actualBulkOccupancy b)+q*actualBulkOccupancy b*(1-actualBulkOccupancy a))*
      ((fA-fB)*(actualBulkCentered ρ s b-actualBulkCentered ρ s a))=
    (fA-fB)*(
      (q-p)*s + (-(p*(1-ρ)+q*ρ))*actualBulkCentered ρ s a+
      (p*ρ+q*(1-ρ))*actualBulkCentered ρ s b+
      (p-q)*s*actualBulkCentered ρ s a*actualBulkCentered ρ s b):=by
  have ha:=actualBulkCenteredDirectedExpansion ρ s hs hχ a b
  have hb:=actualBulkCenteredReverseExpansion ρ s hs hχ a b
  calc
    _=(fA-fB)*(p*(actualBulkOccupancy a*(1-actualBulkOccupancy b)*(actualBulkCentered ρ s b-actualBulkCentered ρ s a))+
         q*(actualBulkOccupancy b*(1-actualBulkOccupancy a)*(actualBulkCentered ρ s b-actualBulkCentered ρ s a))):=by ring
    _=_:=by rw [ha,hb];ring

#print axioms actualBulkCenteredBondExpansion
end
end ASEPTwoPin
