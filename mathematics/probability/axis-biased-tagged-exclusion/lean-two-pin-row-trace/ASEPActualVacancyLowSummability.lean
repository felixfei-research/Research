import ASEPActualVacancyRaiseNumberUniform
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualVacancyLowSummability (γ c ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site) (u:ℕ→Finset Site→ℂ)
    (hu:∀n,Summable fun B=>‖u n B‖^2) (hcard:∀ n B,B.card≠n→u n B=0)
    (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (hW:(∑'n,homogeneousSqMass n (actualVacancyDegreeOutput ρ a (fun k=>actualTaggedDifference j (u k)) n))≠⊤):
    (∑' k:ℕ,actualDegreeLowMass (k+1) (by omega) (actualVacancyCutoffDelta γ c (k+1))
      (actualTaggedDifference j (u (k+1))) (actualTaggedDifference_l2 j _ (hu (k+1))))≠⊤:=by
  let V:=fun n=>actualTaggedDifference j (u n)
  let hV:=fun n=>actualTaggedDifference_l2 j _ (hu n)
  let E:=fun n=>complexExchangeEnergy n (u n)
  let W:=fun n=>homogeneousSqMass n (actualVacancyDegreeOutput ρ a V n)
  let A:=ENNReal.ofReal (‖1-(ρ:ℂ)‖^2)
  let b:=ENNReal.ofReal (‖(Real.sqrt (ρ*(1-ρ)):ℂ)‖^2)
  let d:=ENNReal.ofReal (‖1-2*(ρ:ℂ)‖^2)
  let L:=fun k:ℕ=>actualDegreeLowMass (k+1) (by omega) (actualVacancyCutoffDelta γ c (k+1)) (V (k+1)) (hV (k+1))
  have hA:A≠0:=by
    unfold A
    apply ENNReal.ofReal_ne_zero_iff.2
    have h:(1-(ρ:ℂ))≠0:=by
      intro he
      have hh:=congrArg Complex.re he
      simp at hh
      linarith
    positivity
  obtain ⟨M,hM,hMbound⟩:=actualVacancyRaiseNumberUniform γ c hγ hγ1 hc
  obtain ⟨C,hC⟩:=actualTaggedLoweringLowAll j a
  obtain ⟨N,hN,hNbound⟩:=actualTaggedLowerCoefficients γ c hγ hγ1 hc C
  have hpoint:∀k:ℕ,A*L k≤2*(2*(2*(W (k+1)+b*(M*E k))+b*(N*E (k+2)))+d*(M*E (k+1))):=by
    intro k
    let δ:=actualVacancyCutoffDelta γ c (k+1)
    have hd:0<δ:=actualVacancyCutoffDelta_pos _ _ _
    have hd1:δ≤1:=actualVacancyCutoffDelta_le_one _ _ hc.le _
    have hdπ:δ<Real.pi:=by linarith [Real.two_le_pi]
    have hEt: E (k+2)≠⊤:=ne_top_of_le_ne_top hE (ENNReal.le_tsum (k+2))
    have hr:=hMbound j a (k+1) (by omega) (u k) (u (k+1)) (hu k) (hu (k+1))
    have hl:actualDegreeLowMass (k+1) (by omega) δ (pinSlice a (V (k+2))) (pinSlice_l2 _ a (hV (k+2)))≤ N*E (k+2):=
      (hC (k+1) (by omega) δ hd hd1 hdπ (u (k+2)) (hu (k+2)) hEt (hcard (k+2))).trans (hNbound (k+1) (E (k+2)))
    apply (actualVacancyProjectedRecovery ρ a V hV (k+1) (by omega) δ).trans
    apply mul_le_mul_left'
    apply add_le_add
    · apply mul_le_mul_left'
      apply add_le_add
      · apply mul_le_mul_left'
        apply add_le_add
        · exact actualPhysicalBallMassContraction _ _ _ _ _
        · exact mul_le_mul_left' hr.1 _
      · exact mul_le_mul_left' hl _
    · exact mul_le_mul_left' hr.2 _
  have hEs1:(∑'k:ℕ,E (k+1))≠⊤ :=
    ne_top_of_le_ne_top hE (ENNReal.tsum_comp_le_tsum_of_injective (fun x y h=>by omega) E)
  have hEs2:(∑'k:ℕ,E (k+2))≠⊤ :=
    ne_top_of_le_ne_top hE (ENNReal.tsum_comp_le_tsum_of_injective (fun x y h=>by omega) E)
  have hWs:(∑'k:ℕ,W (k+1))≠⊤ :=
    ne_top_of_le_ne_top hW (ENNReal.tsum_comp_le_tsum_of_injective (fun x y h=>by omega) W)
  have hsum:=ENNReal.tsum_le_tsum hpoint
  repeat first | rw [ENNReal.tsum_mul_left] at hsum | rw [ENNReal.tsum_add] at hsum
  have hfin:2*(2*(2*((∑' k:ℕ,W (k+1))+b*(M*(∑'k:ℕ,E k)))+b*(N*(∑'k:ℕ,E (k+2))))+d*(M*(∑'k:ℕ,E (k+1))))≠⊤:=by
    unfold b d
    change _ at hE
    finiteness
  have hh:=ne_top_of_le_ne_top hfin hsum
  intro ht
  change (∑' k,L k)=⊤ at ht
  rw [ht,ENNReal.mul_top hA] at hh
  exact hh rfl

#print axioms actualVacancyLowSummability
end
end ASEPTwoPin
