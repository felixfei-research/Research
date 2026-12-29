import ASEPActualPalmRPMixedGlobalUniform
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmRPCompletedUniformCutoff (ρ c γ C:ℝ) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hC:0<C) (hC1:C≤1)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (r:ActualGlobalReferenceArrowL2) (hr:Tendsto (fun i=>actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (f i)) atTop (𝓝 r))
:
    let P:=fun i n:ℕ=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let F:=fun i n=>actualDegreeCutoffPack n (P i n) (actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n) (actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n)
    let u:=fun j n=>actualCloudPermutationLp tyEquiv.symm (actualCloudDegreeLpRestriction (f j).1.1 n)
    ActualDoubleUniformCutoffVanishing (fun i j m=>actualRPFormL2
      (↑(F i (m+1) (u j (m+1))-(actualDoubleLogPlateauScalar χ1 χ2 γ ((i+1:ℕ):ℝ) (m+1)) • u j (m+1)):Finset Site→ℂ) (u j (m+1))):=by
  intro P F u
  let V:=(actualPalmCylinderGraph ρ p).topologicalClosure
  let U:=fun (a:V) n=>actualCloudPermutationLp tyEquiv.symm (actualCloudDegreeLpRestriction a.1.1 n)
  let S:=fun i n:ℕ=>actualDoubleLogPlateauScalar χ1 χ2 γ ((i+1:ℕ):ℝ) n
  let D:=fun (i m:ℕ) (a b:V)=>actualRPFormL2 (↑(F i (m+1) (U a (m+1))-(S i (m+1)) • U a (m+1)):Finset Site→ℂ) (U b (m+1))
  obtain ⟨K,hK,hKb⟩:=actualPalmRPMixedGlobalUniform χ1 χ2 hm1 hm2 hb1 hb2 γ c C hγ hγ1 hc hC hC1
  let G:=actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy
  let X:=fun a:V=>‖G a‖
  have hE (a:V):actualPalmCommonGraphE a.1.1=ENNReal.ofReal (X a)^2:=by
    have h:=actualPalmCommonGraphEReferenceNorm ρ hρ hρ1 p hp hpos hx hy a
    rw [h]
    exact (ENNReal.ofReal_pow (norm_nonneg _) 2)
  have hGe (a:V) (n:ℕ):complexExchangeEnergy n (U a n)=complexExchangeEnergy n (actualCloudDegreeLpRestriction a.1.1 n):=by
    change complexExchangeEnergy n (actualCloudPermutation tyEquiv.symm (actualCloudDegreeLpRestriction a.1.1 n))=_
    have he:actualCloudPermutation tyEquiv.symm (actualCloudDegreeLpRestriction a.1.1 n)=actualDiagonalCloudTranslate (-(Pi.single (1:Fin 2) (1:ℤ))) (actualCloudDegreeLpRestriction a.1.1 n):=funext (fun B=>(actualVerticalOrdinaryShiftExact (actualCloudDegreeLpRestriction a.1.1 n) B).2)
    rw [he,actualCloudTranslateEnergy]
  have hfin (a:V):(∑'n,complexExchangeEnergy n (U a n))≠⊤:=by
    simp_rw [hGe]
    exact (actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a.1 a.2).1
  have hUc (a:V) (n:ℕ):∀B,B.card≠n→U a n B=0:=actualCloudPermutationHomogeneous _ _ _ (actualCloudDegreeLpHomogeneous _ _)

  obtain ⟨m,hm⟩:=Metric.tendsto_atTop.mp hr 1 zero_lt_one
  let B:=1+‖r‖+∑i∈Finset.range m,‖G (f i)‖
  have hB:0≤B:=by unfold B;positivity
  have hXB:∀i,X (f i)≤B:=by
    intro i;unfold X
    by_cases hi:i<m
    · exact (Finset.single_le_sum (f:=fun i=>‖G (f i)‖) (fun _ _=>norm_nonneg _) (Finset.mem_range.mpr hi)).trans (by unfold B;linarith [norm_nonneg r])
    · have hh:‖G (f i)-r‖<1:=hm i (le_of_not_gt hi)
      have h1:‖G (f i)‖≤‖G (f i)-r‖+‖r‖:=by simpa using norm_add_le (G (f i)-r) r
      unfold B;linarith [Finset.sum_nonneg (s:=Finset.range m) (fun k _=>norm_nonneg (G (f k)))]
  have hCauchy:∀ε:ℝ,0<ε→∃N:ℕ,∀i≥N,∀j≥N,X (f i-f j)≤ε∧X (f i-f j)≤ε:=by
    intro ε hε
    obtain ⟨m,hm⟩:=Metric.tendsto_atTop.mp hr (ε/2) (by positivity)
    refine ⟨m,fun i hi j hj=>?_⟩
    have hi':‖G (f i)-r‖<ε/2:=hm i hi
    have hj':‖G (f j)-r‖<ε/2:=hm j hj
    have hdist:X (f i-f j)≤ε:=by unfold X;rw [map_sub,show G (f i)-G (f j)=(G (f i)-r)-(G (f j)-r) by abel];linarith [norm_sub_le (G (f i)-r) (G (f j)-r)]
    exact ⟨hdist,hdist⟩
  have hpoint (i m:ℕ) (a b:V):ENNReal.ofReal (‖D i m a b‖^2)≤K*complexExchangeEnergy (m+1) (U a (m+1))*complexExchangeEnergy (m+1) (U b (m+1)):=by
    have H:=hKb ((i+1:ℕ):ℝ) (m+1) (by omega) (U a (m+1)) (U b (m+1)) (hUc _ _) (hUc _ _)
    unfold D F S actualDoubleLogPlateauScalar
    rw [actualDegreeCutoffPackPos (m+1) (by omega)]
    rw [lp.coeFn_sub]
    simp only [show m+1≠0 by omega,if_false]
    exact H
  have hBound (i:ℕ) (I:Finset ℕ) (a b:V):(∑k∈I,‖D i k a b‖)≤√K.toReal*X a*X b:=by
    let Ea:=fun k=>complexExchangeEnergy (k+1) (U a (k+1))
    let Eb:=fun k=>complexExchangeEnergy (k+1) (U b (k+1))
    let Q:=fun k=>‖D i k a b‖
    have hEa:∀k,Ea k≠⊤:=fun k=>ne_top_of_le_ne_top (hfin a) (ENNReal.le_tsum (k+1))
    have hEb:∀k,Eb k≠⊤:=fun k=>ne_top_of_le_ne_top (hfin b) (ENNReal.le_tsum (k+1))
    have h:=ballisticFinitePairCauchy I K hK Ea Eb Q (fun k _=>hEa k) (fun k _=>hEb k) (fun _ _=>norm_nonneg _) (fun k _=>hpoint i k a b)
    have hsum (a:V):(∑k∈I,complexExchangeEnergy (k+1) (U a (k+1)))≤actualPalmCommonGraphE a.1.1:=by
      simp_rw [hGe]
      exact (ENNReal.sum_le_tsum _).trans (ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h=>Nat.add_right_cancel h:Function.Injective (fun k:ℕ=>k+1)) _)
    have hfin' (a:V):actualPalmCommonGraphE a.1.1≠⊤:=by rw [hE];finiteness
    have H:ENNReal.ofReal ((∑k∈I,‖D i k a b‖)^2)≤K*actualPalmCommonGraphE a.1.1*actualPalmCommonGraphE b.1.1:=h.trans (mul_le_mul' (mul_le_mul_left' (hsum a) _) (hsum b))
    have hh:=ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK (hfin' a)) (hfin' b)) H
    change (ENNReal.ofReal ((∑k∈I,‖D i k a b‖)^2)).toReal≤(K*actualPalmCommonGraphE a.1.1*actualPalmCommonGraphE b.1.1).toReal at hh
    rw [hE,hE,ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_pow,ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_ofReal (norm_nonneg _)] at hh
    apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _=>norm_nonneg _) (by unfold X;positivity)).1
    rw [mul_pow,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
    exact hh
  have hU (a b:V) (n:ℕ):U (a-b) n=U a n-U b n:=by
    unfold U
    change actualCloudPermutationLp tyEquiv.symm (actualCloudDegreeLpRestriction (a.1.1-b.1.1) n)=_
    rw [actualBallisticDegreeRestrictionSub,actualCloudPermutationLpSub]
  have hF (i n:ℕ) (hn:0<n) (a b:V):F i n (U (a-b) n)=F i n (U a n)-F i n (U b n):=by
    rw [hU];unfold F;rw [actualDegreeCutoffPackPos n hn,actualDegreeCutoffPackPos n hn,actualDegreeCutoffPackPos n hn]
    apply actualFixedCutoffLpSub
  have hLsub (a b d:GlobalCloudL2):actualRPFormL2 (↑(a-b):Finset Site→ℂ) d=actualRPFormL2 a d-actualRPFormL2 b d:=by
    rw [lp.coeFn_sub]
    exact actualRPForm_sub_left _ _ _ (actualReferenceVecL2 a) (actualReferenceVecL2 b) (actualReferenceVecL2 d)
  have hRsub (a b d:GlobalCloudL2):actualRPFormL2 a (↑(b-d):Finset Site→ℂ)=actualRPFormL2 a b-actualRPFormL2 a d:=by
    rw [lp.coeFn_sub]
    exact actualRPForm_sub_right _ _ _ (actualReferenceVecL2 a) (actualReferenceVecL2 b) (actualReferenceVecL2 d)
  have hL (i k:ℕ) (a b d:V):D i k (a-b) d=D i k a d-D i k b d:=by
    unfold D;rw [hF i (k+1) (by omega),hU,smul_sub,show (F i (k+1) (U a (k+1))-F i (k+1) (U b (k+1)))-(S i (k+1) • U a (k+1)-S i (k+1) • U b (k+1))=(F i (k+1) (U a (k+1))-S i (k+1) • U a (k+1))-(F i (k+1) (U b (k+1))-S i (k+1) • U b (k+1)) by abel,hLsub]
  have hR (i k:ℕ) (a b d:V):D i k a (b-d)=D i k a b-D i k a d:=by
    unfold D;rw [hU,hRsub]
  have hlim (j:ℕ):ActualCutoffNormVanishing (fun i k=>D i k (f j) (f j)):=by
    let a:=f j
    let E:=fun m=>complexExchangeEnergy (m+1) (U a (m+1))
    have hEf:(∑'m,E m)≠⊤:=ne_top_of_le_ne_top (hfin a) (ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h=>Nat.add_right_cancel h:Function.Injective (fun k:ℕ=>k+1)) _)
    have hEn (m:ℕ):E m≠⊤:=ne_top_of_le_ne_top hEf (ENNReal.le_tsum m)
    let B:=fun m=>√K.toReal*(E m).toReal
    have hB (m:ℕ):0≤B m:=by unfold B;positivity
    have hBs:Summable B:=(ENNReal.summable_toReal hEf).mul_left _
    have hD (i m:ℕ):‖D i m a a‖≤B m:=by
      have h:=ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK (hEn m)) (hEn m)) (hpoint i m a a)
      change (ENNReal.ofReal (‖D i m a a‖^2)).toReal≤(K*E m*E m).toReal at h
      rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_mul] at h
      apply (sq_le_sq₀ (norm_nonneg _) (hB m)).1
      unfold B;rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
      exact h.trans_eq (by ring)
    have hlim (m:ℕ):Tendsto (fun i=>‖D i m a a‖) atTop (𝓝 0):=by
      have hF:=actualFixedCutoffLpStrong (m+1) (by omega)
        (fun i=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) (m+1))
        (fun i=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C (i:ℝ) (m+1))
        (fun i=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C (i:ℝ) (m+1))
        (actualCutoffTorusSymbol_tendsto_ae χ1 χ2 h1 h2 hz1 hz2 γ c C (m+1)) (U a (m+1)) (hUc _ _)
      have hf:=hF.comp (tendsto_add_atTop_nat 1)
      have hff:Tendsto (fun i=>F i (m+1) (U a (m+1))) atTop (𝓝 (U a (m+1))):=by
        have he (i:ℕ):F i (m+1) (U a (m+1))=actualFixedCutoffLp (m+1) (by omega) (P i (m+1)) _ _ (U a (m+1)):=actualDegreeCutoffPackPos _ (by omega) _ _ _ _
        simp_rw [he];exact hf
      have hs:Tendsto (fun i=>S i (m+1)) atTop (𝓝 1):=(actualDoubleLogPlateauScalar_tendsto χ1 χ2 h1 h2 hz1 hz2 γ (m+1)).comp (tendsto_add_atTop_nat 1)
      have hd:=hff.sub (hs.smul (tendsto_const_nhds (x:=U a (m+1))))
      have hcont:Continuous (fun x:GlobalCloudL2=>actualRPFormL2 x (U a (m+1))) :=by
        simp_rw [actualRPFormL2OrdinarySkew]
        exact (((actualOrdinaryTranslationSkewPairContinuous (tyEquiv.trans successorEquiv)).comp (continuous_id.prodMk continuous_const)).sub ((actualOrdinaryTranslationSkewPairContinuous tyEquiv).comp (continuous_id.prodMk continuous_const))).neg
      have hh:=(hcont.continuousAt.tendsto.comp hd).norm
      unfold D
      simp only [one_smul,sub_self] at hh
      have hz:actualRPFormL2 (↑(0:GlobalCloudL2):Finset Site→ℂ) (U a (m+1))=0:=by
        rw [←sub_self (U a (m+1)),hLsub,sub_self]
      rw [hz,norm_zero] at hh
      exact hh
    refine ⟨fun i=>Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (hD i) hBs,?_⟩
    exact actualSummableDominatedCount (fun i m=>‖D i m a a‖) B hBs hB (fun _ _=>norm_nonneg _) hD hlim
  exact actualUniformMixedCutoffDensity D hL hR X X √K.toReal B (Real.sqrt_nonneg _) hB (fun _=>norm_nonneg _) (fun _=>norm_nonneg _) hBound f hXB hXB hCauchy hlim

#print axioms actualPalmRPCompletedUniformCutoff
end
end ASEPTwoPin
