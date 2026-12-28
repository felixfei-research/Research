import ASEPActualVacancyGeneralLowCutoff
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualHomogeneousMassDisintegration (f:Finset Site→ℂ):
    (∑'n:ℕ,homogeneousSqMass n f)=∑' B:Finset Site,ENNReal.ofReal (‖f B‖^2):=by
  unfold homogeneousSqMass
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro B
  rw [tsum_eq_single B.card]
  · simp
  · intro n hn
    simp [Ne.symm hn]

theorem actualVacancyOutputMassDisintegration (ρ:ℝ) (a:Site) (V:ℕ→Finset Site→ℂ):
    (∑'n:ℕ,homogeneousSqMass n (actualVacancyDegreeOutput ρ a V n))=
      ∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (fun C=>V C.card C) B‖^2):=by
  rw [←actualHomogeneousMassDisintegration]
  apply tsum_congr
  intro n
  unfold homogeneousSqMass
  apply tsum_congr
  intro B
  split_ifs with h
  · rw [actualVacancyDegreeOutput_exact ρ a V n B h]
  · rfl

def actualGlobalLowTaggedOutput (r:ℕ→ℝ) (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ)
    (hu:∀n,Summable fun B=>‖u n B‖^2) (B:Finset Site):ℂ:=
  if h:0<B.card then actualPhysicalBallProjection B.card h (r B.card)
    (actualTaggedDifference j (u B.card)) (actualTaggedDifference_l2 j _ (hu B.card)) B else 0

theorem actualGlobalLowTaggedOutput_degree (r:ℕ→ℝ) (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ)
    (hu:∀n,Summable fun B=>‖u n B‖^2) (B:Finset Site) (n:ℕ) (hn:0<n) (h:B.card=n):
    actualGlobalLowTaggedOutput r j u hu B=actualPhysicalBallProjection n hn (r n)
      (actualTaggedDifference j (u n)) (actualTaggedDifference_l2 j _ (hu n)) B:=by
  subst n
  unfold actualGlobalLowTaggedOutput
  rw [dif_pos hn]

theorem actualGlobalLowTaggedMass (r:ℕ→ℝ) (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ)
    (hu:∀n,Summable fun B=>‖u n B‖^2):
    (∑' B:Finset Site,ENNReal.ofReal (‖actualGlobalLowTaggedOutput r j u hu B‖^2))=
       ∑' k:ℕ,actualDegreeLowMass (k+1) (by omega) (r (k+1))
           (actualTaggedDifference j (u (k+1))) (actualTaggedDifference_l2 j _ (hu (k+1))):=by
  rw [←actualHomogeneousMassDisintegration]
  have h0:homogeneousSqMass 0 (actualGlobalLowTaggedOutput r j u hu)=0:=by
    unfold homogeneousSqMass
    have hh:(fun B:Finset Site=>if B.card=0 then ENNReal.ofReal (‖actualGlobalLowTaggedOutput r j u hu B‖^2) else 0)=0:=by
      funext B
      split_ifs with h
      · simp [actualGlobalLowTaggedOutput,h]
      · rfl
    rw [hh]
    simp
  let f:=fun n=>homogeneousSqMass n (actualGlobalLowTaggedOutput r j u hu)
  have hs:Function.support f⊆{n:ℕ|0<n}:=by
    intro n hn
    by_contra h
    have hz:n=0:=by simpa using h
    subst n
    exact hn h0
  change (∑'n,f n)=_
  rw [←tsum_subtype_eq_of_support_subset hs]
  let e:ℕ≃{n:ℕ//0<n}:=⟨fun k=>⟨k+1,by omega⟩,fun k=>k.val-1,by intro k;simp,by intro k;apply Subtype.ext;change k.val-1+1=k.val;omega⟩
  change (∑'n:{n:ℕ//0<n},f n.val)=_
  rw [←e.tsum_eq (fun n=>f n.val)]
  apply tsum_congr
  intro k
  change homogeneousSqMass (k+1) (actualGlobalLowTaggedOutput r j u hu)=_
  unfold actualDegreeLowMass homogeneousSqMass
  apply tsum_congr
  intro B
  split_ifs with h
  · rw [actualGlobalLowTaggedOutput_degree r j u hu B (k+1) (by omega) h]
  · rfl

theorem actualGlobalLowTaggedL2 (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site) (u:ℕ→Finset Site→ℂ)
    (hu:∀n,Summable fun B=>‖u n B‖^2) (hcard:∀ n B,B.card≠n→u n B=0)
    (hE:(∑' n,complexExchangeEnergy n (u n))≠⊤)
    (hW:Summable fun B:Finset Site=>‖actualVacancyBlock ρ a (fun C=>actualTaggedDifference j (u C.card) C) B‖^2)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n):
    Summable fun B=>‖actualGlobalLowTaggedOutput r j u hu B‖^2:=by
  have hW':(∑' n,homogeneousSqMass n (actualVacancyDegreeOutput ρ a (fun k=>actualTaggedDifference j (u k)) n))≠⊤:=by
    rw [actualVacancyOutputMassDisintegration,←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hW]
    exact ENNReal.ofReal_ne_top
  have hL:(∑' B:Finset Site,ENNReal.ofReal (‖actualGlobalLowTaggedOutput r j u hu B‖^2))≠⊤:=by
    rw [actualGlobalLowTaggedMass]
    exact actualVacancyGeneralLowSummability γ c C ρ hγ hγ1 hc hC hρ j a u hu hcard hE hW' r hr hrtail
  simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hL

#print axioms actualHomogeneousMassDisintegration
#print axioms actualVacancyOutputMassDisintegration
#print axioms actualGlobalLowTaggedMass
#print axioms actualGlobalLowTaggedL2
end
end ASEPTwoPin
