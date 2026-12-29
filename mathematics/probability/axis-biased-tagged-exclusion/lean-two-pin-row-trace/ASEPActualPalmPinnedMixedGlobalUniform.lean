import ASEPActualPalmPinnedAnchorMixedCutoffLowBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmPinnedMixedGlobalUniform (ρ:ℝ) (tag:TaggedShiftKind) (htag:tag=.horizontalForward∨tag=.verticalForward)
    (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hC1:C≤1):
    ∃K:ℝ≥0∞,K≠⊤∧∀(u g:ℕ→GlobalCloudL2)
      (hU:∀n B,B.card≠n→u n B=0) (hG:∀n B,B.card≠n→g n B=0)
      (hEu:(∑'n,complexExchangeEnergy n (u n))≠⊤) (hEg:(∑'n,complexExchangeEnergy n (g n))≠⊤)
      (i m:ℕ),
      let n:=m+2
      let p:=actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
      let hp:=actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n
      let hb:=actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n
      let s:=actualDoubleLogCutoff χ1 χ2 γ 0 ((i+1:ℕ):ℝ) n
      ENNReal.ofReal (‖actualPhysicalPinnedAnchorForm ρ tag (actualFixedCutoffLp n (by omega) p hp hb (u n)-(s:ℂ) • u n) (g n)‖^2)≤
      K*complexExchangeEnergy n (u n)*complexExchangeEnergy n (g n):=by
  obtain ⟨K,hK,hKb⟩:=actualPinnedAnchorWeightUniform ρ γ c C hγ hγ1 hc hC
  refine ⟨4*K,ENNReal.mul_ne_top (by norm_num) hK,?_⟩
  intro u g hU hG hEu hEg i m
  let r:=C*actualVacancyCutoffDelta γ c (m+2)
  have hr0:0<r:=mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)
  have hr1:r≤1:=by unfold r;exact (mul_le_mul_of_nonneg_left (actualVacancyCutoffDelta_le_one _ _ hc.le _) hC.le).trans (by simpa using hC1)
  have H:=actualPhysicalPinnedAnchorMixedCutoffLowBound ρ tag htag χ1 χ2 hm1 hm2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) hc hC m r le_rfl hr0 hr1 (u (m+2)) (g (m+2)) (hU _) (hG _)
    (ne_top_of_le_ne_top hEu (ENNReal.le_tsum (m+2))) (ne_top_of_le_ne_top hEg (ENNReal.le_tsum (m+2)))
  exact H.trans (mul_le_mul_right' (mul_le_mul_right' (mul_le_mul_left' (hKb m hr1) 4) _) _)

#print axioms actualPalmPinnedMixedGlobalUniform
end
end ASEPTwoPin
