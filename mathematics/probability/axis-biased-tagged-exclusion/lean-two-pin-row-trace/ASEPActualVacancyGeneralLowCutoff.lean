import ASEPActualVacancyLowDiskMonotone
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualVacancyPrefactorTail (γ c C:ℝ) (hγ:0<γ) (hc:0<c) (hC:0<C):
    ∃ N:ℕ,∀ n≥N,C*actualVacancyCutoffDelta γ c n≤actualVacancyCutoffDelta γ (c/2) n:=by
  let y:=max 1 (2*Real.log C/c)
  have hy:0<y:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨N,hN⟩:=exists_nat_gt (y^(1/γ))
  refine ⟨N,?_⟩
  intro n hn
  have hnx: y^(1/γ)≤(n:ℝ)+1:=by
    have hnn:(N:ℝ)≤n:=by exact_mod_cast hn
    linarith
  have hp:=Real.rpow_le_rpow (by positivity:0≤y^(1/γ)) hnx hγ.le
  rw [←Real.rpow_mul hy.le,one_div_mul_cancel hγ.ne',Real.rpow_one] at hp
  have hlog:Real.log C≤(c/2)*((n:ℝ)+1)^γ:=by
    have hyy:2*Real.log C/c≤y:=le_max_right _ _
    have hh:2*Real.log C≤c*((n:ℝ)+1)^γ:=(div_le_iff₀ hc).1 (hyy.trans hp) |>.trans_eq (mul_comm _ _)
    linarith
  unfold actualVacancyCutoffDelta
  rw [←Real.exp_log hC,←Real.exp_add,Real.exp_le_exp]
  linarith

theorem actualVacancyGeneralLowSummability (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site) (u:ℕ→Finset Site→ℂ)
    (hu:∀n,Summable fun B=>‖u n B‖^2) (hcard:∀ n B,B.card≠n→u n B=0)
    (hE:(∑' n,complexExchangeEnergy n (u n))≠⊤)
    (hW:(∑' n,homogeneousSqMass n (actualVacancyDegreeOutput ρ a (fun k=>actualTaggedDifference j (u k)) n))≠⊤)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n):
    (∑' k:ℕ,actualDegreeLowMass (k+1) (by omega) (r (k+1))
      (actualTaggedDifference j (u (k+1))) (actualTaggedDifference_l2 j _ (hu (k+1))))≠⊤:=by
  obtain ⟨N,hN⟩:=actualVacancyPrefactorTail γ c C hγ hc hC
  obtain ⟨N',hN'⟩:=hrtail
  let K:=max N N'
  let V:=fun n=>actualTaggedDifference j (u n)
  let hV:=fun n=>actualTaggedDifference_l2 j _ (hu n)
  let L:=fun k:ℕ=>actualDegreeLowMass (k+1) (by omega) (r (k+1)) (V (k+1)) (hV (k+1))
  let G:=fun k:ℕ=>actualDegreeLowMass (k+1) (by omega) (actualVacancyCutoffDelta γ (c/2) (k+1)) (V (k+1)) (hV (k+1))
  have hG:(∑'k,G k)≠⊤:=actualVacancyLowSummability γ (c/2) ρ hγ hγ1 (by positivity) hρ j a u hu hcard hE hW
  have hL:∀ k,L k≠⊤:=by
    intro k
    apply ne_top_of_le_ne_top _ (actualPhysicalBallMassContraction _ _ _ _ _)
    apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r:=∑' B,‖V (k+1) B‖^2))
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (hV (k+1))]
    unfold homogeneousSqMass
    apply ENNReal.tsum_le_tsum
    intro B
    split_ifs <;> simp [V]
  let f:=fun k:ℕ=>if k<K then L k else 0
  have hf:(∑' k,f k)≠⊤:=by
    rw [tsum_eq_sum (s:=Finset.range K) (fun k hk=>by have hn:¬k<K:=fun hh=>hk (Finset.mem_range.mpr hh); simp [f,hn] )]
    apply ENNReal.sum_ne_top.mpr
    intro k hk
    simp [f,Finset.mem_range.mp hk,hL k]
  have hh:∀k,L k≤f k+G k:=by
    intro k
    by_cases hk:k<K
    · simp [f,hk]
    · simp only [f,hk,if_false,zero_add]
      have hk':K≤k+1:=by omega
      exact actualDegreeLowMass_mono _ _ (hr _) ((hN' _ ((le_max_right _ _).trans hk')).trans (hN _ ((le_max_left _ _).trans hk'))) _ _
  have hsum:=ENNReal.tsum_le_tsum hh
  rw [ENNReal.tsum_add] at hsum
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,hG⟩) hsum

#print axioms actualVacancyPrefactorTail
#print axioms actualVacancyGeneralLowSummability
end
end ASEPTwoPin
