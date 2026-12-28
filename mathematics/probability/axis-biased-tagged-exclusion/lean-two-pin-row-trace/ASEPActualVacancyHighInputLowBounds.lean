import ASEPActualVacancyLowLegSubtraction
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualVacancyHighInputLowBounds (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (j:TaggedShiftKind) (a:Site):
    ∃ K:ℝ≥0∞,K≠⊤ ∧ ∀ (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
      (_hc:∀n B,B.card≠n→u n B=0) (_hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
      (k:ℕ),
      let H:=actualHighTaggedOutput r j u hu
      let hH:=actualHighTaggedOutput_l2 r j u hu
      let L:=actualLowTaggedDegree r j u hu
      actualDegreeLowMass (k+1) (by omega) (r (k+1)) (actualPinCreation a (H k)) (actualPinCreation_l2 a _ (hH k))≤2*(K*complexExchangeEnergy k (u k)+homogeneousSqMass k (L k)) ∧
      actualDegreeLowMass (k+1) (by omega) (r (k+1)) (actualPinCreation a (pinSlice a (H (k+1)))) (actualPinCreation_l2 a _ (pinSlice_l2 _ a (hH (k+1))))≤2*(K*complexExchangeEnergy (k+1) (u (k+1))+homogeneousSqMass (k+1) (L (k+1))) ∧
      actualDegreeLowMass (k+1) (by omega) (r (k+1)) (pinSlice a (H (k+2))) (pinSlice_l2 _ a (hH (k+2)))≤2*(K*complexExchangeEnergy (k+2) (u (k+2))+homogeneousSqMass (k+2) (L (k+2))):=by
  obtain ⟨K,hK,hKb⟩:=actualVacancyCenteredLowBounds γ c C hγ hγ1 hc hC r hr hrtail j a
  refine ⟨K,hK,?_⟩
  intro u hu hcard hE k H hH L
  let V:=fun n=>actualTaggedDifference j (u n)
  let hV:=fun n=>actualTaggedDifference_l2 j _ (hu n)
  let hL:=actualLowTaggedDegree_l2 r j u hu
  have he:∀ n,H n=(fun B=>V n B-L n B):=actualHighTaggedDegree_sub r j u hu hcard
  have h:=hKb u hu hcard hE k
  let δ:=r (k+1)
  constructor
  · have hh:actualPinCreation a (H k)=(fun B=>actualPinCreation a (V k) B-actualPinCreation a (L k) B):=by rw [he,actualPinCreation_sub]
    rw [actualDegreeLowMass_eq _ _ _ _ _ _ (actualL2_sub _ _ (actualPinCreation_l2 a _ (hV k)) (actualPinCreation_l2 a _ (hL k))) hh]
    apply (actualDegreeLowMass_sub _ _ _ _ _ (actualPinCreation_l2 a _ (hV k)) (actualPinCreation_l2 a _ (hL k))).trans
    apply mul_le_mul_left'
    exact add_le_add h.1 ((actualPhysicalBallMassContraction _ _ _ _ (actualPinCreation_l2 a _ (hL k))).trans (actualPinCreation_mass k a _))
  · constructor
    · have hh:actualPinCreation a (pinSlice a (H (k+1)))=
        (fun B=>actualPinCreation a (pinSlice a (V (k+1))) B-actualPinCreation a (pinSlice a (L (k+1))) B):=by rw [he,actualPinSlice_sub,actualPinCreation_sub]
      rw [actualDegreeLowMass_eq _ _ _ _ _ _ (actualL2_sub _ _
        (actualPinCreation_l2 a _ (pinSlice_l2 _ a (hV (k+1)))) (actualPinCreation_l2 a _ (pinSlice_l2 _ a (hL (k+1))))) hh]
      apply (actualDegreeLowMass_sub _ _ _ _ _ (actualPinCreation_l2 a _ (pinSlice_l2 _ a (hV (k+1)))) (actualPinCreation_l2 a _ (pinSlice_l2 _ a (hL (k+1))))).trans
      apply mul_le_mul_left'
      exact add_le_add h.2.1 ((actualPhysicalBallMassContraction _ _ _ _ (actualPinCreation_l2 a _ (pinSlice_l2 _ a (hL (k+1))))).trans (actualNumberProjectionMass (k+1) a _))
    · have hh:pinSlice a (H (k+2))=(fun B=>pinSlice a (V (k+2)) B-pinSlice a (L (k+2)) B):=by rw [he,actualPinSlice_sub]
      rw [actualDegreeLowMass_eq _ _ _ _ _ _ (actualL2_sub _ _ (pinSlice_l2 _ a (hV (k+2))) (pinSlice_l2 _ a (hL (k+2)))) hh]
      apply (actualDegreeLowMass_sub _ _ _ _ _ (pinSlice_l2 _ a (hV (k+2))) (pinSlice_l2 _ a (hL (k+2)))).trans
      apply mul_le_mul_left'
      exact add_le_add h.2.2 ((actualPhysicalBallMassContraction _ _ _ _ (pinSlice_l2 _ a (hL (k+2)))).trans (actualVacancyPinSliceMass (k+1) a _))

#print axioms actualVacancyHighInputLowBounds
end
end ASEPTwoPin
