import ASEPActualPalmCommonPinPhysicalMergedRaise
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem actualNeighborPinDifferenceMass (m:ℕ) (a b:Site) (hab:neighbor a b)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (hG:∀ B,B.card≠m+1→g B=0):
    homogeneousSqMass m (pinDifference a b g)≤
      (2+96*(m:ℝ≥0∞))*complexExchangeEnergy (m+1) g:=by
  rw [pinDifference_decomposition_sub]
  have h1:=homogeneousSqMass_sub m (unmaskedPinDifference a b g)
    (fun C=>maskedPinSlice b a g C-maskedPinSlice a b g C)
  have h2:=homogeneousSqMass_sub m (maskedPinSlice b a g) (maskedPinSlice a b g)
  have hu:=unmaskedPinDifference_neighbor m a b hab g
  have ha:homogeneousSqMass m (maskedPinSlice a b g)≤12*(m:ℝ≥0∞)*complexExchangeEnergy (m+1) g:=by
    exact (maskedPinSlice_mass m a b g).trans (by simpa using actualComplexTwoPinL2 (m+1) g hG hg a b (neighbor_ne _ _ hab))
  have hb:homogeneousSqMass m (maskedPinSlice b a g)≤12*(m:ℝ≥0∞)*complexExchangeEnergy (m+1) g:=by
    exact (maskedPinSlice_mass m b a g).trans (by simpa using actualComplexTwoPinL2 (m+1) g hG hg b a (neighbor_ne _ _ ((neighbor_symm _ _).mp hab)))
  apply h1.trans
  apply le_trans (mul_le_mul_left' (add_le_add hu (h2.trans (mul_le_mul_left' (add_le_add hb ha) _))) _)
  ring_nf
  exact le_rfl

theorem actualPinCreationDifferencePair (a b:Site) (u v:Finset Site→ℂ)
    (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2):
    actualCylinderCoefficientInner v (fun B=>actualPinCreation a u B-actualPinCreation b u B)=
      actualCylinderCoefficientInner (pinDifference a b v) u:=by
  have hF:Summable fun B=>star (v B)*actualPinCreation a u B:=
    (actualCountableComplexPairCauchy _ _ (actualPinCreation_l2 a u hu) hv).1
  have hG:Summable fun B=>star (v B)*actualPinCreation b u B:=
    (actualCountableComplexPairCauchy _ _ (actualPinCreation_l2 b u hu) hv).1
  have hA:Summable fun B=>star (pinSlice a v B)*u B:=
    (actualCountableComplexPairCauchy _ _ hu (pinSlice_l2 v a hv)).1
  have hB:Summable fun B=>star (pinSlice b v B)*u B:=
    (actualCountableComplexPairCauchy _ _ hu (pinSlice_l2 v b hv)).1
  have he:actualCylinderCoefficientInner v (fun B=>actualPinCreation a u B-actualPinCreation b u B)=
      actualCylinderCoefficientInner v (actualPinCreation a u)-actualCylinderCoefficientInner v (actualPinCreation b u):=by
    unfold actualCylinderCoefficientInner
    simp_rw [mul_sub]
    exact hF.tsum_sub hG
  rw [he,actualPinCreationCoefficientAdjoint a u v hu hv,actualPinCreationCoefficientAdjoint b u v hu hv]
  unfold actualCylinderCoefficientInner pinDifference
  rw [←hA.tsum_sub hB]
  apply tsum_congr;intro B
  rw [star_sub,sub_mul]

#print axioms actualNeighborPinDifferenceMass
#print axioms actualPinCreationDifferencePair
end
end ASEPTwoPin
