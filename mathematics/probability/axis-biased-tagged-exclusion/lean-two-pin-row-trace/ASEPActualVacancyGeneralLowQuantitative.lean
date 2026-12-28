import ASEPActualVacancyLowQuantitative
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualVacancyGeneralLowQuantitative (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site) (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n):
    ∃ K:ℝ≥0∞,K≠⊤ ∧ ∀ (u:ℕ→Finset Site→ℂ)
      (hu:∀n,Summable fun B=>‖u n B‖^2) (_hcard:∀ n B,B.card≠n→u n B=0)
      (_hE:(∑'n,complexExchangeEnergy n (u n))≠⊤),
        (∑' B:Finset Site,ENNReal.ofReal (‖actualGlobalLowTaggedOutput r j u hu B‖^2))≤
          K*((∑'n,complexExchangeEnergy n (u n))+
            ∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (fun X=>actualTaggedDifference j (u X.card) X) B‖^2)):=by
  obtain ⟨N,hN⟩:=actualVacancyPrefactorTail γ c C hγ hc hC
  obtain ⟨N',hN'⟩:=hrtail
  obtain ⟨K,hK,hKbound⟩:=actualVacancyLowQuantitative γ (c/2) ρ hγ hγ1 (by positivity) hρ j a
  let M:=max N N'
  refine ⟨4*(M:ℝ≥0∞)+K,by finiteness,?_⟩
  intro u hu hcard hE
  let V:=fun n=>actualTaggedDifference j (u n)
  let hV:=fun n=>actualTaggedDifference_l2 j _ (hu n)
  let E:=fun n=>complexExchangeEnergy n (u n)
  let W:=fun B:Finset Site=>ENNReal.ofReal (‖actualVacancyBlock ρ a (fun X=>V X.card X) B‖^2)
  let L:=fun k:ℕ=>actualDegreeLowMass (k+1) (by omega) (r (k+1)) (V (k+1)) (hV (k+1))
  let G:=fun k:ℕ=>actualDegreeLowMass (k+1) (by omega) (actualVacancyCutoffDelta γ (c/2) (k+1)) (V (k+1)) (hV (k+1))
  have hG:(∑'k,G k)≤K*((∑' n,E n)+(∑' B,W B)):=by
    have hh:=hKbound u hu hcard hE
    rw [actualVacancyOutputMassDisintegration] at hh
    exact hh
  have hpoint:∀k,L k≤4*(M:ℝ≥0∞)*E (k+1)+G k:=by
    intro k
    by_cases hk:k<M
    · apply (actualPhysicalBallMassContraction _ _ _ _ _).trans
      apply (actualTaggedDifferenceEnergy j (k+1) (u (k+1))).trans
      have hm:(↑(k+1):ℝ≥0∞)≤M:=by exact_mod_cast (show k+1≤M by omega)
      exact (mul_le_mul_right' (mul_le_mul_left' hm 4) _).trans (le_add_of_nonneg_right (zero_le _))
    · have hk':M≤k+1:=by omega
      apply (actualDegreeLowMass_mono _ _ (hr _) ((hN' _ ((le_max_right _ _).trans hk')).trans (hN _ ((le_max_left _ _).trans hk'))) _ _).trans
      exact le_add_of_nonneg_left (zero_le _)
  have hsum:=ENNReal.tsum_le_tsum hpoint
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_left] at hsum
  rw [actualGlobalLowTaggedMass]
  change (∑' k,L k)≤_
  have hEs:(∑'k:ℕ,E (k+1))≤(∑'n,E n):=ENNReal.tsum_comp_le_tsum_of_injective (fun x y h=>by omega) E
  apply hsum.trans
  apply (add_le_add (mul_le_mul_left' hEs _) hG).trans
  change 4*(M:ℝ≥0∞)*(∑'n,E n)+K*((∑'n,E n)+(∑'B,W B))≤(4*(M:ℝ≥0∞)+K)*((∑'n,E n)+(∑'B,W B))
  rw [add_mul]
  exact add_le_add (mul_le_mul_left' (le_add_of_nonneg_right (zero_le _)) _) le_rfl

#print axioms actualVacancyGeneralLowQuantitative
end
end ASEPTwoPin
