import ASEPActualPalmCutRaisingSquaredGlobalStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualPalmCutRaisingPhysicalCoeff (ρ:ℝ) (j:TaggedShiftKind) (f:Finset Site→ℂ) (B:Finset Site):ℂ:=
  -2*(Real.sqrt (ρ*(1-ρ)):ℂ)*actualCutRaisingCoeff (squeezeSite (-actualPalmDirection j)) (squeezeSite (actualPalmDirection j)) f B

theorem actualPalmRemovedConnectorRaisingSplit (ρ:ℝ) (j:TaggedShiftKind) (n:ℕ) (f:Finset Site→ℂ)
    (hf:∀B,B.card≠n→f B=0) (B:Finset Site) (hB:B.card=n+1):
    actualPalmRemovedConnectorAnchor ρ j f B=
      -(Real.sqrt (ρ*(1-ρ)):ℂ)*
        (actualPinCreation (squeezeSite (actualPalmDirection j)) (actualPalmTaggedDifference j f) B-
          actualPinCreation (squeezeSite (-actualPalmDirection j)) (actualPalmTaggedDifference (actualPalmReverseTagKind j) f) B)+
      actualPalmCutRaisingPhysicalCoeff ρ j f B:=by
  rw [actualPalmRemovedConnectorAnchorRaise ρ j n f hf B hB]
  unfold actualPalmCutRaisingPhysicalCoeff actualCutRaisingCoeff
  ring

theorem actualPalmCutRaisingPhysicalForm (ρ:ℝ) (j:TaggedShiftKind) (u v:GlobalCloudL2):
    actualCylinderCoefficientInner v (actualPalmCutRaisingPhysicalCoeff ρ j u)=
      -2*(Real.sqrt (ρ*(1-ρ)):ℂ)*actualPalmCutRaiseForm j u v:=by
  unfold actualPalmCutRaiseForm actualCylinderCoefficientInner actualPalmCutRaisingPhysicalCoeff
  rw [←tsum_mul_left]
  apply tsum_congr;intro B;ring

theorem actualPalmCutRaisingDegreeZero (j:TaggedShiftKind) (f:Finset Site→ℂ) (hf:∀B,B.card≠0→f B=0):
    actualCutRaisingCoeff (squeezeSite (-actualPalmDirection j)) (squeezeSite (actualPalmDirection j)) f=0:=by
  let a:=squeezeSite (-actualPalmDirection j)
  let b:=squeezeSite (actualPalmDirection j)
  have hab:a≠b:=actualPalmPinEndpointsDistinct j
  funext B
  rw [actualCutRaisingCoeffExact a b hab]
  split_ifs with h
  · have hA:a∈B.erase b:=Finset.mem_erase.mpr ⟨hab,h.1⟩
    have hn:(B.erase b).card≠0:=Nat.ne_of_gt (Finset.card_pos.mpr ⟨a,hA⟩)
    rw [hf _ hn,hf _ (by rwa [swapSet_card]),sub_self]
    rfl

  · rfl

#print axioms actualPalmRemovedConnectorRaisingSplit
#print axioms actualPalmCutRaisingPhysicalForm
#print axioms actualPalmCutRaisingDegreeZero
end
end ASEPTwoPin
