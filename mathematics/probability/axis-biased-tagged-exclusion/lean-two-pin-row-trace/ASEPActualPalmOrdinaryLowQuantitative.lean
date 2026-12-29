import ASEPActualPalmOrdinaryVerticalLowQuantitative
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualOrdinaryLowShiftQuantitative (axis:Fin 2) (rev:Bool) (γ c C ρ:ℝ)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:ρ<1)
    (a:Site) (r:ℕ→ℝ) (hr:∀n,0≤r n) (hr1:∀n,r n≤1) (hrtail:∀n,r n≤C*actualVacancyCutoffDelta γ c n):
    ∃K:ℝ≥0∞,K≠⊤∧∀(u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
    (hU:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤),
    let p:Fin 2→ℤ:=if rev then Pi.single axis 1 else -(Pi.single axis 1)
    let j:=actualOrdinaryUnitTag axis rev
    (∑'k:ℕ,actualDegreeLowMass (k+1) (by omega) (r (k+1))
      (actualDiagonalCloudDifference p (u (k+1))) (actualDiagonalCloudDifference_l2 p _ (hu (k+1))))≤
      K*((∑'n,complexExchangeEnergy n (u n))+(∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2))):=by
  fin_cases axis
  · cases rev
    · obtain ⟨K,hK,hKb⟩:=actualVacancyGeneralLowQuantitative γ c C ρ hγ hγ1 hc hC hρ .horizontalForward a r hr ⟨0,fun n _=>hrtail n⟩
      refine ⟨K,hK,fun u hu hU hE=>?_⟩
      have h:=hKb u hu hU hE
      rw [actualGlobalLowTaggedMass] at h
      exact h
    · obtain ⟨K,hK,hKb⟩:=actualVacancyGeneralLowQuantitative γ c C ρ hγ hγ1 hc hC hρ .horizontalReverse a r hr ⟨0,fun n _=>hrtail n⟩
      refine ⟨K,hK,fun u hu hU hE=>?_⟩
      have h:=hKb u hu hU hE
      rw [actualGlobalLowTaggedMass] at h
      exact h
  · simpa [actualOrdinaryUnitTag] using actualOrdinaryVerticalLowShiftQuantitative rev γ c C ρ hγ hγ1 hc hC hρ a r hr hr1 hrtail

#print axioms actualOrdinaryLowShiftQuantitative
end
end ASEPTwoPin
