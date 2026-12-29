import ASEPActualPalmUniformCutoffAssembly
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000
theorem actualPalmCutGlobalMixedBound (j:TaggedShiftKind) (hj:j=.horizontalForward∨j=.verticalForward)
    (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (M1 M2 γ c C:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C):
    ∃K:ℝ≥0∞,K≠⊤∧∀(u g:ℕ→GlobalCloudL2)
      (hU:∀n B,B.card≠n→u n B=0) (hG:∀n B,B.card≠n→g n B=0)
      (hEu:(∑'n,complexExchangeEnergy n (u n))≠⊤) (hEg:(∑'n,complexExchangeEnergy n (g n))≠⊤)
      (i:ℕ) (I:Finset ℕ),
      let p:=fun n=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
      let hp:=fun n=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n
      let hb:=fun n=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n
      let F:=fun n=>actualDegreeCutoffPack n (p n) (hp n) (hb n)
      ENNReal.ofReal ((∑k∈I,‖actualPalmCutRaiseForm j (u (k+1)) (F (k+2) (g (k+2)))-
        actualPalmCutRaiseForm j (F (k+1) (u (k+1))) (g (k+2))‖)^2)≤
      K*(∑'n,complexExchangeEnergy n (u n))*(∑'n,complexExchangeEnergy n (g n)):=by
  obtain ⟨K,hK,hKb⟩:=actualPalmCutWeightUniform (M1+M2) γ c C (by positivity) hγ hγ1 hc hC
  obtain ⟨N,hN⟩:=actualVacancyPrefactorTail γ c C hγ hc hC
  let K0:=K+36*actualPalmCutTraceWeight N
  have hK0:K0≠⊤:=by unfold K0 actualPalmCutTraceWeight;finiteness
  refine ⟨K0,hK0,?_⟩
  intro u g hU hG hEu hEg i I p hp hb F
  let Eu:=fun k=>complexExchangeEnergy (k+1) (u (k+1))
  let Eg:=fun k=>complexExchangeEnergy (k+2) (g (k+2))
  let P:=fun k=>‖actualPalmCutRaiseForm j (u (k+1)) (F (k+2) (g (k+2)))-
        actualPalmCutRaiseForm j (F (k+1) (u (k+1))) (g (k+2))‖
  have hEuf:∀k,Eu k≠⊤:=fun k=>ne_top_of_le_ne_top hEu (ENNReal.le_tsum (k+1))
  have hEgf:∀k,Eg k≠⊤:=fun k=>ne_top_of_le_ne_top hEg (ENNReal.le_tsum (k+2))
  have hpair (k:ℕ):ENNReal.ofReal ((P k)^2)≤K0*Eu k*Eg k:=by
    by_cases hk:N≤k
    · let r:=C*actualVacancyCutoffDelta γ c (k+1)
      let s:=C*actualVacancyCutoffDelta γ c (k+2)
      have hr0:0<r:=mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)
      have hs0:0<s:=mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)
      have hr1:r≤1:=(hN (k+1) (by omega)).trans (actualVacancyCutoffDelta_le_one _ _ (by positivity) _)
      have hs1:s≤1:=(hN (k+2) (by omega)).trans (actualVacancyCutoffDelta_le_one _ _ (by positivity) _)
      have H:=actualPalmCutAdjacentCutoffBound k j hj χ1 χ2 hm1 hm2 hb1 hb2 M1 M2 γ c C ((i+1:ℕ):ℝ) r s hM1 hM2 (by push_cast;linarith [show 0≤(i:ℝ) by positivity]) hγ hγ1 hc hC hLip1 hLip2 le_rfl le_rfl hr0 hr1 hs0 hs1 (u (k+1)) (g (k+2)) (hU _) (hG _) (hEuf _) (hEgf _)
      unfold P F
      rw [actualDegreeCutoffPackPos (k+1) (by omega),actualDegreeCutoffPackPos (k+2) (by omega)]
      exact H.trans (mul_le_mul_right' (mul_le_mul_right' ((hKb k hr1 hs1).trans le_self_add) _) _)
    · let U:=actualFixedCutoffLp (k+1) (by omega) (p (k+1)) (hp _) (hb _) (u (k+1))
      let G:=actualFixedCutoffLp (k+2) (by omega) (p (k+2)) (hp _) (hb _) (g (k+2))
      have hUf:complexExchangeEnergy (k+1) U≠⊤:=ne_top_of_le_ne_top (hEuf k) (actualFixedCutoffLpEnergy _ _ _ _ _ _)
      have hGf:complexExchangeEnergy (k+2) G≠⊤:=ne_top_of_le_ne_top (hEgf k) (actualFixedCutoffLpEnergy _ _ _ _ _ _)
      have h1:=actualPalmCutRaisingBound k j hj (u (k+1)) G (actualFixedCutoffLpHomogeneous _ _ _ _ _ _) (hEuf k) hGf
      have h2:=actualPalmCutRaisingBound k j hj U (g (k+2)) (hG _) hUf (hEgf k)
      have h1':ENNReal.ofReal (‖actualPalmCutRaiseForm j (u (k+1)) G‖^2)≤(9*actualPalmCutTraceWeight k)*Eu k*Eg k:=by
        apply h1.trans
        apply (mul_le_mul_right' (mul_le_mul_left' (actualFixedCutoffLpEnergy _ _ _ _ _ _) _) _).trans_eq
        unfold Eu Eg;ring
      have h2':ENNReal.ofReal (‖actualPalmCutRaiseForm j U (g (k+2))‖^2)≤(9*actualPalmCutTraceWeight k)*Eu k*Eg k:=by
        apply h2.trans
        apply (mul_le_mul_left' (mul_le_mul_left' (actualFixedCutoffLpEnergy _ _ _ _ _ _) _) _).trans_eq
        unfold Eu Eg;ring
      unfold P F
      rw [actualDegreeCutoffPackPos (k+1) (by omega),actualDegreeCutoffPackPos (k+2) (by omega)]
      apply (actualNormSubSquareBound _ _).trans
      apply (mul_le_mul_left' (add_le_add h1' h2') 2).trans
      rw [show 2*((9*actualPalmCutTraceWeight k)*Eu k*Eg k+(9*actualPalmCutTraceWeight k)*Eu k*Eg k)=36*actualPalmCutTraceWeight k*Eu k*Eg k by ring]
      have hhead:actualPalmCutTraceWeight k≤actualPalmCutTraceWeight N:=by unfold actualPalmCutTraceWeight;gcongr;omega
      exact mul_le_mul_right' (mul_le_mul_right' ((mul_le_mul_left' hhead 36).trans le_add_self) _) _
  have hh:=ballisticFinitePairCauchy I K0 hK0 Eu Eg P (fun k _=>hEuf k) (fun k _=>hEgf k) (fun _ _=>norm_nonneg _) (fun k _=>hpair k)
  exact hh.trans (mul_le_mul' (mul_le_mul_left' ((ENNReal.sum_le_tsum _).trans (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective _)) _) ((ENNReal.sum_le_tsum _).trans (ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h=>Nat.add_right_cancel h:Function.Injective (fun k:ℕ=>k+2)) _)))

#print axioms actualPalmCutGlobalMixedBound
end
end ASEPTwoPin
