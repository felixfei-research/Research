import ASEPActualVacancyDoubleLogPlateau
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualVacancyCenteredLowBounds (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (j:TaggedShiftKind) (a:Site):
    ∃ K:ℝ≥0∞,K≠⊤ ∧ ∀ (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
      (_hc:∀n B,B.card≠n→u n B=0) (_hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
      (k:ℕ),
      let V:=fun n=>actualTaggedDifference j (u n)
      let hV:=fun n=>actualTaggedDifference_l2 j _ (hu n)
      actualDegreeLowMass (k+1) (by omega) (r (k+1)) (actualPinCreation a (V k)) (actualPinCreation_l2 a _ (hV k))≤K*complexExchangeEnergy k (u k) ∧
      actualDegreeLowMass (k+1) (by omega) (r (k+1)) (actualPinCreation a (pinSlice a (V (k+1)))) (actualPinCreation_l2 a _ (pinSlice_l2 _ a (hV (k+1))))≤K*complexExchangeEnergy (k+1) (u (k+1)) ∧
      actualDegreeLowMass (k+1) (by omega) (r (k+1)) (pinSlice a (V (k+2))) (pinSlice_l2 _ a (hV (k+2)))≤K*complexExchangeEnergy (k+2) (u (k+2)):=by
  obtain ⟨N,hN⟩:=actualVacancyPrefactorTail γ c C hγ hc hC
  obtain ⟨N',hN'⟩:=hrtail
  let P:=max N N'
  obtain ⟨M,hM,hMb⟩:=actualVacancyRaiseNumberUniform γ (c/2) hγ hγ1 (by positivity)
  obtain ⟨K,hK⟩:=actualTaggedLoweringLowAll j a
  obtain ⟨Q,hQ,hQb⟩:=actualTaggedLowerCoefficients γ (c/2) hγ hγ1 (by positivity) K
  let A:=4*((P+2:ℕ):ℝ≥0∞)+M+Q
  refine ⟨A,by unfold A;finiteness,?_⟩
  intro u hu hcard hE k V hV
  have hMq:M≤A:=by unfold A;exact (le_add_of_nonneg_left (zero_le _)).trans (le_add_of_nonneg_right (zero_le _))
  have hQq:Q≤A:=by unfold A;exact le_add_of_nonneg_left (zero_le _)
  have hPq:4*((P+2:ℕ):ℝ≥0∞)≤A:=by unfold A;exact (le_add_of_nonneg_right (zero_le _)).trans (le_add_of_nonneg_right (zero_le _))
  by_cases hk:P≤k+1
  · let δ:=actualVacancyCutoffDelta γ (c/2) (k+1)
    have hd:0<δ:=actualVacancyCutoffDelta_pos _ _ _
    have hd1:δ≤1:=actualVacancyCutoffDelta_le_one _ _ (by positivity) _
    have hdπ:δ<Real.pi:=by linarith [Real.two_le_pi]
    have hrad:r (k+1)≤δ:=(hN' _ ((le_max_right _ _).trans hk)).trans (hN _ ((le_max_left _ _).trans hk))
    have hE2:complexExchangeEnergy (k+2) (u (k+2))≠⊤:=ne_top_of_le_ne_top hE (ENNReal.le_tsum (k+2))
    have hR:=hMb j a (k+1) (by omega) (u k) (u (k+1)) (hu k) (hu (k+1))
    have hL:actualDegreeLowMass (k+1) (by omega) δ (pinSlice a (V (k+2))) (pinSlice_l2 _ a (hV (k+2)))≤Q*complexExchangeEnergy (k+2) (u (k+2)):=
      (hK (k+1) (by omega) δ hd hd1 hdπ (u (k+2)) (hu (k+2)) hE2 (hcard (k+2))).trans (hQb (k+1) _)
    exact ⟨(actualDegreeLowMass_mono _ _ (hr _) hrad _ _).trans (hR.1.trans (mul_le_mul_right' hMq _)),
      (actualDegreeLowMass_mono _ _ (hr _) hrad _ _).trans (hR.2.trans (mul_le_mul_right' hMq _)),
      (actualDegreeLowMass_mono _ _ (hr _) hrad _ _).trans (hL.trans (mul_le_mul_right' hQq _))⟩
  · have hNk:(k:ℝ≥0∞)≤((P+2:ℕ):ℝ≥0∞):=by exact_mod_cast (show k≤P+2 by omega)
    have hNk1:((k+1:ℕ):ℝ≥0∞)≤((P+2:ℕ):ℝ≥0∞):=by exact_mod_cast (show k+1≤P+2 by omega)
    have hNk2:((k+2:ℕ):ℝ≥0∞)≤((P+2:ℕ):ℝ≥0∞):=by exact_mod_cast (show k+2≤P+2 by omega)
    constructor
    · apply (actualPhysicalBallMassContraction _ _ _ _ _).trans
      apply (actualPinCreation_mass k a _).trans
      apply (actualTaggedDifferenceEnergy j k (u k)).trans
      exact mul_le_mul_right' ((mul_le_mul_left' hNk 4).trans hPq) _
    · constructor
      · apply (actualPhysicalBallMassContraction _ _ _ _ _).trans
        apply (actualNumberProjectionMass (k+1) a _).trans
        apply (actualTaggedDifferenceEnergy j (k+1) (u (k+1))).trans
        exact mul_le_mul_right' ((mul_le_mul_left' hNk1 4).trans hPq) _
      · apply (actualPhysicalBallMassContraction _ _ _ _ _).trans
        apply (actualVacancyPinSliceMass (k+1) a _).trans
        apply (actualTaggedDifferenceEnergy j (k+2) (u (k+2))).trans
        exact mul_le_mul_right' ((mul_le_mul_left' hNk2 4).trans hPq) _

#print axioms actualVacancyCenteredLowBounds
end
end ASEPTwoPin
