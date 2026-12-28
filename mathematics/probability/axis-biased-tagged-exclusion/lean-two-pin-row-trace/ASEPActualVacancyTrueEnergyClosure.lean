import ASEPActualVacancyCompletedLowIdentification
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualVacancyTrueEnergyClosure (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site) (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (u:ℕ→ℕ→Finset Site→ℂ) (hu:∀ k n,Summable fun B=>‖u k n B‖^2)
    (hcard:∀ k n B,B.card≠n→u k n B=0)
    (hE0:∀ k,(∑'n,complexExchangeEnergy n (u k n))≠⊤)
    (hW:∀ k,Summable fun B=>‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j (u k)) B‖^2)
    (hE:∀ k l,(∑' n,complexExchangeEnergy n (fun B=>u k n B-u l n B))≠⊤)
    (hCauchy:∀ ε:ℝ,0<ε→∃ N:ℕ,∀ k≥N,∀ l≥N,
      (∑' n,complexExchangeEnergy n (fun B=>u k n B-u l n B))+
       (∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j (u k)) B-
           actualVacancyBlock ρ a (actualFullTaggedCoefficients j (u l)) B‖^2))≤ENNReal.ofReal ε):
    ∃ (hL:∀ k,Summable fun B=>‖actualGlobalLowTaggedOutput r j (u k) (hu k) B‖^2)
       (V:ℕ→GlobalCloudL2) (W L:GlobalCloudL2),
        (∀n,Tendsto (fun k=>actualTaggedDegreeLp j (u k n) (hu k n)) atTop (𝓝 (V n))) ∧
        Tendsto (fun k=>actualFullVacancyLp ρ a j (u k) (hW k)) atTop (𝓝 W) ∧
        Tendsto (fun k=>actualGlobalLowTaggedLp r j (u k) (hu k) (hL k)) atTop (𝓝 L) ∧
        V 0=0 ∧ (∀ B:Finset Site,W B=actualVacancyBlock ρ a (fun X=>V X.card X) B) ∧
        (∀ B:Finset Site,L B=if h:0<B.card then actualDegreeBallLp B.card h (r B.card) (V B.card) B else 0):=by
  classical
  have hCE:∀ ε:ℝ,0<ε→∃ N:ℕ,∀ k≥N,∀ l≥N,
      (∑' n,complexExchangeEnergy n (fun B=>u k n B-u l n B))≤ENNReal.ofReal ε:=by
    intro ε hε
    obtain ⟨N,hN⟩:=hCauchy ε hε
    exact ⟨N,fun k hk l hl=>(le_add_of_nonneg_right (zero_le _)).trans (hN k hk l hl)⟩
  have hCW:∀ ε:ℝ,0<ε→∃ N:ℕ,∀ k≥N,∀ l≥N,
       (∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j (u k)) B-
           actualVacancyBlock ρ a (actualFullTaggedCoefficients j (u l)) B‖^2))≤ENNReal.ofReal ε:=by
    intro ε hε
    obtain ⟨N,hN⟩:=hCauchy ε hε
    exact ⟨N,fun k hk l hl=>(le_add_of_nonneg_left (zero_le _)).trans (hN k hk l hl)⟩
  choose V hV using fun n=>actualVacancyTaggedDegreeLimit j n u hu hcard hCE
  obtain ⟨W,hWlim⟩:=actualFullVacancyLpLimit ρ a j u hW hCW
  obtain ⟨hL,L,hLlim⟩:=actualVacancyLowCompletion γ c C ρ hγ hγ1 hc hC hρ j a r hr hrtail u hu hcard hE0 hW hE hCauchy
  refine ⟨hL,V,W,L,hV,hWlim,hLlim,?_,actualVacancyLimitComponentExact ρ a j u hu hW V hV W hWlim,
    actualVacancyLowLimitComponentExact j r u hu hL V hV L hLlim⟩
  have hzero:∀ k,actualTaggedDegreeLp j (u k 0) (hu k 0)=0:=by
    intro k
    apply lp.ext
    funext B
    exact actualTaggedDifference_zero j (u k 0) (hcard k 0) B
  exact tendsto_nhds_unique (hV 0) (tendsto_const_nhds.congr' (Eventually.of_forall (fun k=>(hzero k).symm)))

#print axioms actualVacancyTrueEnergyClosure
end
end ASEPTwoPin
