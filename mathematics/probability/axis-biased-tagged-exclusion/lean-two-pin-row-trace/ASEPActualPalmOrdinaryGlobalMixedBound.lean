import ASEPActualPalmConveyorCompletedUniformSquaredCutoff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000
theorem actualPalmOrdinaryGlobalMixedBound (a b:Site) (hab:neighbor a b) (k:Fin 2→ℤ) (hk:∃j:Fin 2,k=Pi.single j 1∨k= -(Pi.single j 1))
    (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (M1 M2 γ c C:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C):
    ∃K:ℝ≥0∞,K≠⊤∧∀(u g:ℕ→GlobalCloudL2)
      (hU:∀n B,B.card≠n→u n B=0) (hG:∀n B,B.card≠n→g n B=0)
      (hEu:(∑'n,complexExchangeEnergy n (u n))≠⊤) (hEg:(∑'n,complexExchangeEnergy n (g n))≠⊤)
      (hL:(∑'m:ℕ,homogeneousSqMass (m+1) (actualDiagonalCloudDifference k (actualFixedBallLp (m+1) (by omega) (min 1 (C*actualVacancyCutoffDelta γ c (m+1))) (u (m+1)))))≠⊤)
      (i:ℕ) (I:Finset ℕ),
      let p:=fun n=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
      let hp:=fun n=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n
      let hb:=fun n=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n
      let F:=fun n=>actualDegreeCutoffPack n (p n) (hp n) (hb n)
      ENNReal.ofReal ((∑m∈I,‖actualOrdinaryPinDeltaPair a b k (u (m+1)) (F (m+2) (g (m+2)))-
        actualOrdinaryPinDeltaPair a b k (F (m+1) (u (m+1))) (g (m+2))‖)^2)≤
      K*((∑'n,complexExchangeEnergy n (u n))+(∑'m:ℕ,homogeneousSqMass (m+1) (actualDiagonalCloudDifference k (actualFixedBallLp (m+1) (by omega) (min 1 (C*actualVacancyCutoffDelta γ c (m+1))) (u (m+1))))))*(∑'n,complexExchangeEnergy n (g n)):=by
  obtain ⟨K,hK,hKb⟩:=actualOrdinaryPinWeightsUniform γ c C hγ hγ1 hc hC
  obtain ⟨N,hN⟩:=actualVacancyPrefactorTail γ c C hγ hc hC
  let K':=3*(98*ENNReal.ofReal ((M1+M2)^2)+8*K)
  let K0:=K'+4*((2+96*((N+1:ℕ):ℝ≥0∞))*((N+1:ℕ):ℝ≥0∞))
  have hK0:K0≠⊤:=by unfold K0 K';finiteness
  refine ⟨K0,hK0,?_⟩
  intro u g hU hG hEu hEg hL i I p hp hb F
  let Eu:=fun k=>complexExchangeEnergy (k+1) (u (k+1))
  let Eg:=fun k=>complexExchangeEnergy (k+2) (g (k+2))
  let P:=fun m=>‖actualOrdinaryPinDeltaPair a b k (u (m+1)) (F (m+2) (g (m+2)))-
        actualOrdinaryPinDeltaPair a b k (F (m+1) (u (m+1))) (g (m+2))‖
  have hEuf:∀k,Eu k≠⊤:=fun k=>ne_top_of_le_ne_top hEu (ENNReal.le_tsum (k+1))
  have hEgf:∀k,Eg k≠⊤:=fun k=>ne_top_of_le_ne_top hEg (ENNReal.le_tsum (k+2))
  let L:=fun m:ℕ=>homogeneousSqMass (m+1) (actualDiagonalCloudDifference k (actualFixedBallLp (m+1) (by omega) (min 1 (C*actualVacancyCutoffDelta γ c (m+1))) (u (m+1))))
  let M:=fun m=>Eu m+L m
  have hLf:∀m,L m≠⊤:=fun m=>ne_top_of_le_ne_top hL (ENNReal.le_tsum m)
  have hMf:∀m,M m≠⊤:=fun m=>ENNReal.add_ne_top.mpr ⟨hEuf m,hLf m⟩
  have hpair (m:ℕ):ENNReal.ofReal ((P m)^2)≤K0*M m*Eg m:=by
    by_cases hm:N≤m
    · let r:=C*actualVacancyCutoffDelta γ c (m+1)
      let s:=C*actualVacancyCutoffDelta γ c (m+2)
      have hr0:0<r:=mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)
      have hs0:0<s:=mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)
      have hr1:r≤1:=(hN (m+1) (by omega)).trans (actualVacancyCutoffDelta_le_one _ _ (by positivity) _)
      have hs1:s≤1:=(hN (m+2) (by omega)).trans (actualVacancyCutoffDelta_le_one _ _ (by positivity) _)
      have H:=actualOrdinaryPinAdjacentCutoffBound m a b hab k hk χ1 χ2 hm1 hm2 hb1 hb2 M1 M2 γ c C ((i+1:ℕ):ℝ) r s hM1 hM2 (by push_cast;linarith [show 0≤(i:ℝ) by positivity])
        hγ hγ1 hc hC hLip1 hLip2 le_rfl le_rfl hr0 hr1 hs0 hs1 (u (m+1)) (g (m+2)) (hU _) (hG _) (hEuf _) (hEgf _)
      have he:L m=homogeneousSqMass (m+1) (actualDiagonalCloudDifference k (actualFixedBallLp (m+1) (by omega) r (u (m+1)))):=by unfold L;rw [min_eq_right hr1]
      unfold P F
      rw [actualDegreeCutoffPackPos (m+1) (by omega),actualDegreeCutoffPackPos (m+2) (by omega)]
      apply H.trans
      rw [←he]
      obtain ⟨hkp,hkc⟩:=hKb m hr1 hs1
      calc
        _≤3*((98*ENNReal.ofReal ((M1+M2)^2)+4*K)*Eu m*Eg m+4*K*Eg m*L m):=by
          exact mul_le_mul_left' (add_le_add (mul_le_mul_right' (mul_le_mul_right' (add_le_add_left (mul_le_mul_left' hkc 4) _) _) _) (mul_le_mul_right' (mul_le_mul_right' (mul_le_mul_left' hkp 4) _) _)) _
        _≤K'*(Eu m+L m)*Eg m:=by
          rw [show K'*(Eu m+L m)*Eg m=K'*Eu m*Eg m+K'*Eg m*L m by ring,mul_add]
          apply add_le_add
          · rw [←mul_assoc,←mul_assoc]
            apply mul_le_mul_right';apply mul_le_mul_right';unfold K';gcongr;norm_num
          · rw [←mul_assoc,←mul_assoc]
            apply mul_le_mul_right';apply mul_le_mul_right';unfold K'
            calc
              _=3*(4*K):=by ring
              _≤_:=by gcongr;exact (mul_le_mul_right' (by norm_num: (4:ℝ≥0∞)≤8) K).trans (le_add_of_nonneg_left (zero_le _))
        _≤K0*M m*Eg m:=mul_le_mul_right' (mul_le_mul_right' le_self_add _) _
    · let U:=actualFixedCutoffLp (m+1) (by omega) (p (m+1)) (hp _) (hb _) (u (m+1))
      let G:=actualFixedCutoffLp (m+2) (by omega) (p (m+2)) (hp _) (hb _) (g (m+2))
      let H:= (2+96*((m+1:ℕ):ℝ≥0∞))*((m+1:ℕ):ℝ≥0∞)
      have h1:=actualOrdinaryPinDeltaPairBound (m+1) a b hab k hk (u (m+1)) G (hU _) (actualFixedCutoffLpHomogeneous _ _ _ _ _ _)
      have h2:=actualOrdinaryPinDeltaPairBound (m+1) a b hab k hk U (g (m+2)) (actualFixedCutoffLpHomogeneous _ _ _ _ _ _) (hG _)
      have h1':ENNReal.ofReal (‖actualOrdinaryPinDeltaPair a b k (u (m+1)) G‖^2)≤H*Eu m*Eg m:=by
        apply h1.trans
        have hE:=actualFixedCutoffLpEnergy (m+2) (by omega) (p (m+2)) (hp _) (hb _) (g (m+2))
        change complexExchangeEnergy (m+2) G≤Eg m at hE
        apply (mul_le_mul_right' (mul_le_mul_left' hE _) _).trans_eq
        unfold H Eu;ring
      have h2':ENNReal.ofReal (‖actualOrdinaryPinDeltaPair a b k U (g (m+2))‖^2)≤H*Eu m*Eg m:=by
        apply h2.trans
        have hE:=actualFixedCutoffLpEnergy (m+1) (by omega) (p (m+1)) (hp _) (hb _) (u (m+1))
        change complexExchangeEnergy (m+1) U≤Eu m at hE
        apply (mul_le_mul_left' (mul_le_mul_left' hE _) _).trans_eq
        unfold H Eg;ring
      unfold P F
      rw [actualDegreeCutoffPackPos (m+1) (by omega),actualDegreeCutoffPackPos (m+2) (by omega)]
      apply (actualNormSubSquareBound _ _).trans
      apply (mul_le_mul_left' (add_le_add h1' h2') 2).trans
      rw [show 2*(H*Eu m*Eg m+H*Eu m*Eg m)=4*H*Eu m*Eg m by ring]
      have hhead:H≤(2+96*((N+1:ℕ):ℝ≥0∞))*((N+1:ℕ):ℝ≥0∞):=by unfold H;gcongr <;> omega
      have he:4*H≤K0:=(mul_le_mul_left' hhead 4).trans (by unfold K0; exact le_add_self)
      exact mul_le_mul' (mul_le_mul' he le_self_add) le_rfl
  have hh:=ballisticFinitePairCauchy I K0 hK0 M Eg P (fun m _=>hMf m) (fun m _=>hEgf m) (fun _ _=>norm_nonneg _) (fun m _=>hpair m)
  apply hh.trans
  have hS:(∑m∈I,M m)≤(∑'n,complexExchangeEnergy n (u n))+(∑'m,L m):=by
    unfold M;rw [Finset.sum_add_distrib]
    exact add_le_add ((ENNReal.sum_le_tsum _).trans (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective _)) (ENNReal.sum_le_tsum _)
  exact mul_le_mul' (mul_le_mul_left' hS _) ((ENNReal.sum_le_tsum _).trans (ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h=>Nat.add_right_cancel h:Function.Injective (fun k:ℕ=>k+2)) _))

#print axioms actualPalmOrdinaryGlobalMixedBound
end
end ASEPTwoPin
