import ASEPActualVacancyLowCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualFullTaggedCoefficients (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ) (B:Finset Site):ℂ:=
  actualTaggedDifference j (u B.card) B

theorem actualFullTaggedCoefficients_sub (j:TaggedShiftKind) (f g:ℕ→Finset Site→ℂ):
    actualFullTaggedCoefficients j (fun n B=>f n B-g n B)=
      (fun B=>actualFullTaggedCoefficients j f B-actualFullTaggedCoefficients j g B):=by
  funext B
  unfold actualFullTaggedCoefficients
  rw [actualTaggedDifference_sub]

theorem actualVacancyLowCompletion (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:ρ<1)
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
    ∃ hL:∀ k,Summable fun B=>‖actualGlobalLowTaggedOutput r j (u k) (hu k) B‖^2,
      ∃ v:GlobalCloudL2,Tendsto (fun k=>actualGlobalLowTaggedLp r j (u k) (hu k) (hL k)) atTop (𝓝 v):=by
  let hL:=fun k=>actualGlobalLowTaggedL2 γ c C ρ hγ hγ1 hc hC hρ j a (u k) (hu k) (hcard k) (hE0 k) (hW k) r hr hrtail
  refine ⟨hL,?_⟩
  apply actualVacancyGlobalLowCauchy γ c C ρ hγ hγ1 hc hC hρ j a r hr hrtail u hu hcard hE hL
  intro ε hε
  obtain ⟨N,hN⟩:=hCauchy ε hε
  refine ⟨N,?_⟩
  intro k hk l hl
  change (∑'n,complexExchangeEnergy n (fun B=>u k n B-u l n B))+
    (∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j (fun n B=>u k n B-u l n B)) B‖^2))≤_
  simp_rw [actualFullTaggedCoefficients_sub,actualVacancyBlock_sub]
  exact hN k hk l hl

#print axioms actualFullTaggedCoefficients_sub
#print axioms actualVacancyLowCompletion
end
end ASEPTwoPin
