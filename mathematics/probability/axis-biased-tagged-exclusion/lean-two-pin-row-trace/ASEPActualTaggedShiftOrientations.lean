import ASEPActualVacancyCutoffCoefficients
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

inductive TaggedShiftKind where
  | horizontalForward
  | horizontalReverse
  | verticalForward
  | verticalReverse

def actualTaggedDifference (j:TaggedShiftKind) (g:Finset Site→ℂ):Finset Site→ℂ:=
  match j with
  | .horizontalForward=>actualDiagonalCloudDifference (-(Pi.single (0:Fin 2) 1)) g
  | .horizontalReverse=>actualDiagonalCloudDifference (Pi.single (0:Fin 2) 1) g
  | .verticalForward=>actualForwardTaggedDifference g
  | .verticalReverse=>actualReverseTaggedDifference g

theorem actualTaggedDifference_l2 (j:TaggedShiftKind) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualTaggedDifference j g B‖^2:=by
  cases j
  · exact actualDiagonalCloudDifference_l2 _ g hg
  · exact actualDiagonalCloudDifference_l2 _ g hg
  · exact actualForwardTaggedDifference_l2 g hg
  · exact actualReverseTaggedDifference_l2 g hg

theorem actualTaggedDifferenceEnergy (j:TaggedShiftKind) (n:ℕ) (g:Finset Site→ℂ):
    homogeneousSqMass n (actualTaggedDifference j g)≤4*(n:ℝ≥0∞)*complexExchangeEnergy n g:=by
  cases j
  · apply (actualFullHorizontalShiftEnergy n g).trans
    calc
      _=1*(n:ℝ≥0∞)*complexExchangeEnergy n g:=by rw [one_mul]
      _≤_:=mul_le_mul_right' (mul_le_mul_right' (by norm_num: (1:ℝ≥0∞)≤4) _) _
  · apply (actualFullHorizontalShiftEnergy_neg n g).trans
    calc
      _=1*(n:ℝ≥0∞)*complexExchangeEnergy n g:=by rw [one_mul]
      _≤_:=mul_le_mul_right' (mul_le_mul_right' (by norm_num: (1:ℝ≥0∞)≤4) _) _
  · exact actualFullForwardTaggedShiftEnergy n g
  · exact actualFullReverseTaggedShiftEnergy n g

theorem actualTaggedDifference_card (j:TaggedShiftKind) (n:ℕ) (g:Finset Site→ℂ) (hcard:∀ B,B.card≠n→g B=0):
    ∀ B,B.card≠n→actualTaggedDifference j g B=0:=by
  intro B hB
  cases j
  · change g (jointShiftCloud (-(-(Pi.single (0:Fin 2) 1))) B)-g B=0
    rw [hcard _ (by rwa [jointShiftCloud_card]),hcard B hB,sub_self]
  · change g (jointShiftCloud (-(Pi.single (0:Fin 2) 1)) B)-g B=0
    rw [hcard _ (by rwa [jointShiftCloud_card]),hcard B hB,sub_self]
  · change g (successorCloud (tyCloud B))-g B=0
    rw [hcard _ (by simpa [successorCloud,tyCloud] using hB),hcard B hB,sub_self]
  · change g (tyInvCloud (predecessorCloud B))-g B=0
    rw [hcard _ (by rwa [tyInvCloud_card,predecessorCloud_card]),hcard B hB,sub_self]

def taggedLowBoundA (m:ℕ) (δ:ℝ) (E:ℝ≥0∞):ℝ≥0∞:=
  ENNReal.ofReal (2*(m:ℝ)*(δ/Real.pi))*(m:ℝ≥0∞)*((1+192*(m:ℝ≥0∞))*E)
def taggedLowBoundB (m:ℕ) (δ:ℝ) (E:ℝ≥0∞):ℝ≥0∞:=
  ENNReal.ofReal (144*δ^2*(Real.log (2+((m+1:ℕ):ℝ)/δ))^2)*((m+1:ℕ)*16*((36000*((m+1:ℕ):ℝ≥0∞))*E))
def taggedLowBoundC (C m:ℕ) (δ:ℝ) (E:ℝ≥0∞):ℝ≥0∞:=
  (C:ℝ≥0∞)*((2+96*(m:ℝ≥0∞)^2*ENNReal.ofReal (δ^2))*E)

theorem actualTaggedLoweringLowAll (j:TaggedShiftKind) (a:Site):
    ∃ C:ℕ,∀ (m:ℕ) (hm:0<m) (δ:ℝ) (_hδ:0<δ) (_hδ1:δ≤1) (_hδπ:δ<Real.pi)
      (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (_hE:complexExchangeEnergy (m+1) g≠⊤)
      (_hcard:∀ B,B.card≠m+1→g B=0),
    actualDegreeLowMass m hm δ (pinSlice a (actualTaggedDifference j g)) (pinSlice_l2 _ a (actualTaggedDifference_l2 j g hg))≤
      2*(2*(taggedLowBoundA m δ (complexExchangeEnergy (m+1) g)+taggedLowBoundB m δ (complexExchangeEnergy (m+1) g))+
        taggedLowBoundC C m δ (complexExchangeEnergy (m+1) g)):=by
  cases j
  · obtain ⟨C,hC⟩:=actualOrdinaryTaggedLoweringUnitLow (-(Pi.single (0:Fin 2) 1)) ⟨0,Or.inr rfl⟩ a
    refine ⟨C,?_⟩
    intro m hm δ hδ hδ1 hδπ g hg hE hcard
    apply (hC m hm δ hδ hδ1 g hg hE hcard).trans
    change 2*(taggedLowBoundB m δ _+taggedLowBoundC C m δ _)≤_
    gcongr
    exact le_trans (le_add_of_nonneg_left (zero_le _)) (by rw [two_mul];exact le_add_of_nonneg_right (zero_le _))
  · obtain ⟨C,hC⟩:=actualOrdinaryTaggedLoweringUnitLow (Pi.single (0:Fin 2) 1) ⟨0,Or.inl rfl⟩ a
    refine ⟨C,?_⟩
    intro m hm δ hδ hδ1 hδπ g hg hE hcard
    apply (hC m hm δ hδ hδ1 g hg hE hcard).trans
    change 2*(taggedLowBoundB m δ _+taggedLowBoundC C m δ _)≤_
    gcongr
    exact le_trans (le_add_of_nonneg_left (zero_le _)) (by rw [two_mul];exact le_add_of_nonneg_right (zero_le _))
  · exact actualForwardTaggedLoweringLow a
  · exact actualReverseTaggedLoweringLow a

#print axioms actualTaggedDifferenceEnergy
#print axioms actualTaggedDifference_card
#print axioms actualTaggedLoweringLowAll
end
end ASEPTwoPin
