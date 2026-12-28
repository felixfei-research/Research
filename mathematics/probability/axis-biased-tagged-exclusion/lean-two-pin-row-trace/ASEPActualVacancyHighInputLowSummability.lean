import ASEPActualVacancyHighInputLowBounds
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualLowTaggedDegreeMassDisintegrate (r:ℕ→ℝ) (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2):
    (∑'n:ℕ,homogeneousSqMass n (actualLowTaggedDegree r j u hu n))=
      ∑'B:Finset Site,ENNReal.ofReal (‖actualGlobalLowTaggedOutput r j u hu B‖^2):=by
  rw [←actualHomogeneousMassDisintegration]
  apply tsum_congr
  intro n
  unfold homogeneousSqMass
  apply tsum_congr
  intro B
  split_ifs with h
  · subst n
    unfold actualLowTaggedDegree actualLowDegreeOutput actualGlobalLowTaggedOutput
    split_ifs <;> rfl
  · rfl

theorem actualVacancyHighInputLowSummability (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site) (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
    (hcard:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (hW:Summable fun B:Finset Site=>‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n):
      let H:=actualHighTaggedOutput r j u hu
      let hH:=actualHighTaggedOutput_l2 r j u hu
      (∑' k:ℕ,actualDegreeLowMass (k+1) (by omega) (r (k+1)) (actualPinCreation a (H k)) (actualPinCreation_l2 a _ (hH k)))≠⊤ ∧
      (∑' k:ℕ,actualDegreeLowMass (k+1) (by omega) (r (k+1)) (actualPinCreation a (pinSlice a (H (k+1)))) (actualPinCreation_l2 a _ (pinSlice_l2 _ a (hH (k+1)))))≠⊤ ∧
      (∑' k:ℕ,actualDegreeLowMass (k+1) (by omega) (r (k+1)) (pinSlice a (H (k+2))) (pinSlice_l2 _ a (hH (k+2))))≠⊤:=by
  intro H hH
  obtain ⟨K,hK,hKb⟩:=actualVacancyHighInputLowBounds γ c C hγ hγ1 hc hC r hr hrtail j a
  let E:=fun n=>complexExchangeEnergy n (u n)
  let L:=fun n=>homogeneousSqMass n (actualLowTaggedDegree r j u hu n)
  have hL:(∑'n,L n)≠⊤:=by
    unfold L
    rw [actualLowTaggedDegreeMassDisintegrate,←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _)
      (actualGlobalLowTaggedL2 γ c C ρ hγ hγ1 hc hC hρ j a u hu hcard hE hW r hr hrtail)]
    exact ENNReal.ofReal_ne_top
  have h:∀n,(∑'k:ℕ,2*(K*E (k+n)+L (k+n)))≠⊤:=by
    intro n
    have hEN:(∑'k:ℕ,E (k+n))≠⊤:=ne_top_of_le_ne_top hE (ENNReal.tsum_comp_le_tsum_of_injective (fun x y h=>by omega) E)
    have hLN:(∑'k:ℕ,L (k+n))≠⊤:=ne_top_of_le_ne_top hL (ENNReal.tsum_comp_le_tsum_of_injective (fun x y h=>by omega) L)
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,ENNReal.tsum_mul_left]
    finiteness
  exact ⟨ne_top_of_le_ne_top (h 0) (ENNReal.tsum_le_tsum (fun k=>(hKb u hu hcard hE k).1)),
    ne_top_of_le_ne_top (h 1) (ENNReal.tsum_le_tsum (fun k=>(hKb u hu hcard hE k).2.1)),
    ne_top_of_le_ne_top (h 2) (ENNReal.tsum_le_tsum (fun k=>(hKb u hu hcard hE k).2.2))⟩

#print axioms actualLowTaggedDegreeMassDisintegrate
#print axioms actualVacancyHighInputLowSummability
end
end ASEPTwoPin
