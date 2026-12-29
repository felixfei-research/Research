import ASEPActualPalmCommonPinOrdinarySplit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

def actualPalmVerticalConveyorRaise (u:Finset Site→ℂ) (B:Finset Site):ℂ:=
  actualPinCreation (squeezeSite (0,1)) (actualVerticalAnchorConveyorDifference false u) B-
    actualPinCreation (squeezeSite (0,-1)) (actualVerticalAnchorConveyorDifference true u) B

theorem actualPalmRemovedConnectorAnchorReverse (ρ:ℝ) (j:TaggedShiftKind) (f:Finset Site→ℂ) (B:Finset Site):
    actualPalmRemovedConnectorAnchor ρ (actualPalmReverseTagKind j) f B=
      -actualPalmRemovedConnectorAnchor ρ j f B:=by
  unfold actualPalmRemovedConnectorAnchor actualPalmTagPureSkew actualPureSkewConnector
  rw [actualPalmReverseTagDirection,neg_neg,actualPalmReverseTagEquiv,Equiv.symm_symm,Equiv.swap_comm (squeezeSite (actualPalmDirection j)) (squeezeSite (-actualPalmDirection j))]
  ring

def actualPalmRemovedConnectorWeighted (ρ:ℝ) (p:Fin 4→ℝ) (u:Finset Site→ℂ) (B:Finset Site):ℂ:=
  ∑i:Fin 4,(p i:ℂ)*actualPalmRemovedConnectorAnchor ρ (actualNearestTagKind i) u B

theorem actualPalmRemovedConnectorWeightedAxes (ρ:ℝ) (p:Fin 4→ℝ) (u:Finset Site→ℂ) (B:Finset Site):
    actualPalmRemovedConnectorWeighted ρ p u B=
      ∑j:Fin 2,(actualPalmTaggedVelocity p j:ℂ)*actualPalmRemovedConnectorAnchor ρ (actualPalmAxisForward j) u B:=by
  obtain ⟨h0,h1⟩:=actualPalmTaggedVelocityAxes p
  unfold actualPalmRemovedConnectorWeighted
  rw [Fin.sum_univ_four,Fin.sum_univ_two,h0,h1]
  change (p 0:ℂ)*actualPalmRemovedConnectorAnchor ρ .horizontalForward u B+
      (p 1:ℂ)*actualPalmRemovedConnectorAnchor ρ .horizontalReverse u B+
      (p 2:ℂ)*actualPalmRemovedConnectorAnchor ρ .verticalForward u B+
      (p 3:ℂ)*actualPalmRemovedConnectorAnchor ρ .verticalReverse u B=_
  rw [show actualPalmRemovedConnectorAnchor ρ .horizontalReverse u B=
        -actualPalmRemovedConnectorAnchor ρ .horizontalForward u B from actualPalmRemovedConnectorAnchorReverse ρ .horizontalForward u B,
      show actualPalmRemovedConnectorAnchor ρ .verticalReverse u B=
        -actualPalmRemovedConnectorAnchor ρ .verticalForward u B from actualPalmRemovedConnectorAnchorReverse ρ .verticalForward u B]
  change _=((p 0-p 1:ℝ):ℂ)*actualPalmRemovedConnectorAnchor ρ .horizontalForward u B+
        ((p 2-p 3:ℝ):ℂ)*actualPalmRemovedConnectorAnchor ρ .verticalForward u B
  push_cast
  ring

theorem actualPalmRemovedConnectorAxisRaise (ρ:ℝ) (j:Fin 2) (n:ℕ) (u:Finset Site→ℂ)
    (hU:∀ B,B.card≠n→u B=0) (B:Finset Site) (hB:B.card=n+1):
    actualPalmRemovedConnectorAnchor ρ (actualPalmAxisForward j) u B=
      -(Real.sqrt (ρ*(1-ρ)):ℂ)*(actualPalmAxisAnchorOrdinaryRaise j u B+
        (if j=1 then actualPalmVerticalConveyorRaise u B else 0))+
        actualPalmCutRaisingPhysicalCoeff ρ (actualPalmAxisForward j) u B:=by
  rw [actualPalmRemovedConnectorRaisingSplit ρ _ n u hU B hB]
  have hpin (a:Site) (f g:Finset Site→ℂ):actualPinCreation a (fun C=>f C+g C) B=actualPinCreation a f B+actualPinCreation a g B:=by
    unfold actualPinCreation;split_ifs <;> simp
  have hF:=funext (fun C=>(actualPalmAxisPhysicalDifferenceSplit j u C).1)
  have hR:=funext (fun C=>(actualPalmAxisPhysicalDifferenceSplit j u C).2)
  rw [hF,hR,hpin,hpin]
  have hj:j=0∨j=1:=by fin_cases j <;> simp
  rcases hj with rfl|rfl
  · unfold actualPalmAxisAnchorOrdinaryRaise
    simp [actualPalmAxisForward,actualPalmDirection,actualPinCreation]
  · unfold actualPalmAxisAnchorOrdinaryRaise actualPalmVerticalConveyorRaise
    simp only [show (1:Fin 2)≠0 by decide,if_neg,if_pos rfl,actualPalmAxisForward,actualPalmDirection,show -((0,1):Site)=(0,-1) by decide,if_true,if_false]
    ring

theorem actualPalmCommonPinPhysicalMergedRaise (ρ:ℝ) (p:Fin 4→ℝ) (a:Site) (n:ℕ) (u:GlobalCloudL2)
    (hU:∀ B,B.card≠n→u B=0) (B:Finset Site) (hB:B.card=n+1):
    (ρ:ℂ)*actualPalmRemovedConnectorWeighted ρ p u B=
      -2*(Real.sqrt (ρ*(1-ρ)):ℂ)*actualPinCreation a (actualPalmMergedOrdinaryDriftCloud ρ (actualPalmTaggedVelocity p) u) B-
      (ρ:ℂ)*(Real.sqrt (ρ*(1-ρ)):ℂ)*
        ((∑j:Fin 2,(actualPalmTaggedVelocity p j:ℂ)*actualPalmAxisAnchorOrdinaryDifference a j u B)+
          (actualPalmTaggedVelocity p 1:ℂ)*actualPalmVerticalConveyorRaise u B)+
      (ρ:ℂ)*(∑j:Fin 2,(actualPalmTaggedVelocity p j:ℂ)*actualPalmCutRaisingPhysicalCoeff ρ (actualPalmAxisForward j) u B):=by
  rw [actualPalmRemovedConnectorWeightedAxes]
  simp_rw [actualPalmRemovedConnectorAxisRaise ρ _ n u hU B hB]
  have h:=actualPalmCommonOrdinaryRaiseSplit ρ (actualPalmTaggedVelocity p) a u B
  rw [Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two] at *
  norm_num
  linear_combination -(Real.sqrt (ρ*(1-ρ)):ℂ)*h

#print axioms actualPalmRemovedConnectorWeightedAxes
#print axioms actualPalmCommonPinPhysicalMergedRaise
end
end ASEPTwoPin
