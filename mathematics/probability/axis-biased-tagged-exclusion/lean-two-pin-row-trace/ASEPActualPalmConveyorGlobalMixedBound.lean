import ASEPActualPalmCommonCompletedUniformSquaredCutoff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualNormSubSquareBound (x y:ℂ):
    ENNReal.ofReal (‖x-y‖^2)≤2*(ENNReal.ofReal (‖x‖^2)+ENNReal.ofReal (‖y‖^2)):=by
  rw [←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (‖x‖-‖y‖),norm_sub_le x y,sq_nonneg (‖x-y‖),mul_nonneg (norm_nonneg (x-y)) (sub_nonneg.mpr (norm_sub_le x y))]

theorem actualPalmConveyorGlobalMixedBound (rev:Bool) (b:Site)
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
      ENNReal.ofReal ((∑k∈I,‖actualPalmConveyorRaisePair rev b (u (k+1)) (F (k+2) (g (k+2)))-
        actualPalmConveyorRaisePair rev b (F (k+1) (u (k+1))) (g (k+2))‖)^2)≤
      K*(∑'n,complexExchangeEnergy n (u n))*(∑'n,complexExchangeEnergy n (g n)):=by
  obtain ⟨K,hK,hKb⟩:=actualPalmConveyorRaiseWeightUniform (M1+M2) γ c C (by positivity) hγ hγ1 hc hC
  obtain ⟨N,hN⟩:=actualVacancyPrefactorTail γ c C hγ hc hC
  let K0:=K+4*actualPalmConveyorRaiseHighWeight N
  have hK0:K0≠⊤:=by unfold K0 actualPalmConveyorRaiseHighWeight;finiteness
  refine ⟨K0,hK0,?_⟩
  intro u g hU hG hEu hEg i I p hp hb F
  let Eu:=fun k=>complexExchangeEnergy (k+1) (u (k+1))
  let Eg:=fun k=>complexExchangeEnergy (k+2) (g (k+2))
  let P:=fun k=>‖actualPalmConveyorRaisePair rev b (u (k+1)) (F (k+2) (g (k+2)))-
        actualPalmConveyorRaisePair rev b (F (k+1) (u (k+1))) (g (k+2))‖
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
      have H:=actualPalmConveyorRaiseAdjacentCutoffBound k rev b χ1 χ2 hm1 hm2 hb1 hb2 M1 M2 γ c C ((i+1:ℕ):ℝ) r s hM1 hM2 (by push_cast;linarith [show 0≤(i:ℝ) by positivity]) hγ hγ1 hc hC hLip1 hLip2 le_rfl le_rfl hr0 hr1 hs0 hs1 (u (k+1)) (g (k+2)) (hU _) (hG _) (hEuf _) (hEgf _)
      unfold P F
      rw [actualDegreeCutoffPackPos (k+1) (by omega),actualDegreeCutoffPackPos (k+2) (by omega)]
      exact H.trans (mul_le_mul_right' (mul_le_mul_right' ((hKb k hr1 hs1).trans le_self_add) _) _)
    · let U:=actualFixedCutoffLp (k+1) (by omega) (p (k+1)) (hp _) (hb _) (u (k+1))
      let G:=actualFixedCutoffLp (k+2) (by omega) (p (k+2)) (hp _) (hb _) (g (k+2))
      have h1:=actualPalmConveyorRaiseHigh rev k b (u (k+1)) G (hU _) (actualFixedCutoffLpHomogeneous _ _ _ _ _ _)
      have h2:=actualPalmConveyorRaiseHigh rev k b U (g (k+2)) (actualFixedCutoffLpHomogeneous _ _ _ _ _ _) (hG _)
      have h1':ENNReal.ofReal (‖actualPalmConveyorRaisePair rev b (u (k+1)) G‖^2)≤actualPalmConveyorRaiseHighWeight k*Eu k*Eg k:=h1.trans (mul_le_mul_left' (actualFixedCutoffLpEnergy _ _ _ _ _ _) _)
      have h2':ENNReal.ofReal (‖actualPalmConveyorRaisePair rev b U (g (k+2))‖^2)≤actualPalmConveyorRaiseHighWeight k*Eu k*Eg k:=h2.trans (mul_le_mul_right' (mul_le_mul_left' (actualFixedCutoffLpEnergy _ _ _ _ _ _) _) _)
      unfold P F
      rw [actualDegreeCutoffPackPos (k+1) (by omega),actualDegreeCutoffPackPos (k+2) (by omega)]
      apply (actualNormSubSquareBound _ _).trans
      apply (mul_le_mul_left' (add_le_add h1' h2') 2).trans
      rw [show 2*(actualPalmConveyorRaiseHighWeight k*Eu k*Eg k+actualPalmConveyorRaiseHighWeight k*Eu k*Eg k)=4*actualPalmConveyorRaiseHighWeight k*Eu k*Eg k by ring]
      have hhead:actualPalmConveyorRaiseHighWeight k≤actualPalmConveyorRaiseHighWeight N:=by unfold actualPalmConveyorRaiseHighWeight;gcongr;omega
      exact mul_le_mul_right' (mul_le_mul_right' ((mul_le_mul_left' hhead 4).trans le_add_self) _) _
  have hh:=ballisticFinitePairCauchy I K0 hK0 Eu Eg P (fun k _=>hEuf k) (fun k _=>hEgf k) (fun _ _=>norm_nonneg _) (fun k _=>hpair k)
  exact hh.trans (mul_le_mul' (mul_le_mul_left' ((ENNReal.sum_le_tsum _).trans (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective _)) _) ((ENNReal.sum_le_tsum _).trans (ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h=>Nat.add_right_cancel h:Function.Injective (fun k:ℕ=>k+2)) _)))

#print axioms actualNormSubSquareBound
#print axioms actualPalmConveyorGlobalMixedBound
end
end ASEPTwoPin
