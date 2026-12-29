import ASEPActualPalmOrdinaryGraphLowBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmOrdinaryCompletedUniformCutoff (ρ c γ C:ℝ) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hC:0<C)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (a b:Site) (hab:neighbor a b) (axis:Fin 2) (rev:Bool)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (M1 M2:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (r:ActualGlobalReferenceArrowL2) (hr:Tendsto (fun i=>actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (f i)) atTop (𝓝 r))
    (g:ActualPalmArrowL2) (hg:Tendsto (fun i=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (f i)) atTop (𝓝 g))
:
    let k:Fin 2→ℤ:=if rev then Pi.single axis 1 else -(Pi.single axis 1)
    let P:=fun i n:ℕ=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let F:=fun i n=>actualDegreeCutoffPack n (P i n) (actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n) (actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n)
    let u:=fun j n=>actualCloudDegreeLpRestriction (f j).1.1 n
    ∀ε:ℝ,0<ε→∃N:ℕ,∀i≥N,∀j≥N,∀I:Finset ℕ,
      (∑m∈I,‖actualOrdinaryPinDeltaPair a b k (u j (m+1)) (F i (m+2) (u j (m+2)))-
        actualOrdinaryPinDeltaPair a b k (F i (m+1) (u j (m+1))) (u j (m+2))‖)≤ε:=by
  intro k P F u
  let V:=(actualPalmCylinderGraph ρ p).topologicalClosure
  let U:=fun (a:V) n=>actualCloudDegreeLpRestriction a.1.1 n
  let Q:=actualOrdinaryPinDeltaPair a b k
  let D:=fun (i m:ℕ) (a b:V)=>Q (U a (m+1)) (F i (m+2) (U b (m+2)))-
        Q (F i (m+1) (U a (m+1))) (U b (m+2))


  have hk:∃j:Fin 2,k=Pi.single j 1∨k= -(Pi.single j 1):=by refine ⟨axis,?_⟩;cases rev <;> simp [k]
  obtain ⟨K,hK,hKb⟩:=actualPalmOrdinaryGlobalMixedBound a b hab k hk χ1 χ2 hm1 hm2 hb1 hb2 M1 M2 γ c C hM1 hM2 hLip1 hLip2 hγ hγ1 hc hC
  obtain ⟨L,hL,hLb⟩:=actualPalmOrdinaryGraphLowBound axis rev γ c C ρ hγ hγ1 hc hC hρ hρ1 p hp hpos hx hy
  let R:=actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy
  let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
  let X:=fun a:V=>‖R a‖+‖G a‖
  have hX (a:V):0≤X a:=by unfold X;positivity
  have hE (a:V):actualPalmCommonGraphE a.1.1≤ENNReal.ofReal ((X a)^2):=by
    rw [actualPalmCommonGraphEReferenceNorm ρ hρ hρ1 p hp hpos hx hy a]
    apply ENNReal.ofReal_le_ofReal
    exact (sq_le_sq₀ (norm_nonneg _) (hX a)).2 (by unfold X R;linarith [norm_nonneg (G a)])
  have hfin (a:V):(∑'n,complexExchangeEnergy n (U a n))≠⊤:=(actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a.1 a.2).1
  have hLow (a:V):actualPalmOrdinaryGraphLow axis rev γ c C a.1.1≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top hL ENNReal.ofReal_ne_top) (le_add_self.trans (hLb a))
  have hM (a:V):actualPalmCommonGraphE a.1.1+actualPalmOrdinaryGraphLow axis rev γ c C a.1.1≠⊤:=ENNReal.add_ne_top.mpr ⟨hfin a,hLow a⟩
  have ht:Tendsto (fun i=>X (f i)) atTop (𝓝 (‖r‖+‖g‖)):=hr.norm.add hg.norm
  obtain ⟨m,hm⟩:=Metric.tendsto_atTop.mp ht 1 zero_lt_one
  let B:=1+(‖r‖+‖g‖)+∑i∈Finset.range m,X (f i)
  have hB:0≤B:=by unfold B;exact add_nonneg (by positivity) (Finset.sum_nonneg fun i _=>hX _)
  have hXB:∀i,X (f i)≤B:=by
    intro i
    by_cases hi:i<m
    · exact (Finset.single_le_sum (f:=fun i=>X (f i)) (fun i _=>hX _) (Finset.mem_range.mpr hi)).trans (by unfold B;linarith [norm_nonneg r,norm_nonneg g])
    · have hh:=hm i (le_of_not_gt hi)
      rw [Real.dist_eq] at hh
      unfold B;linarith [(abs_lt.mp hh).2,Finset.sum_nonneg (s:=Finset.range m) (fun i _=>hX (f i))]
  have hCauchy:∀ε:ℝ,0<ε→∃N:ℕ,∀i≥N,∀j≥N,X (f i-f j)≤ε∧X (f i-f j)≤ε:=by
    intro ε hε
    obtain ⟨m,hm⟩:=Metric.tendsto_atTop.mp hr (ε/4) (by positivity)
    obtain ⟨n,hn⟩:=Metric.tendsto_atTop.mp hg (ε/4) (by positivity)
    refine ⟨max m n,fun i hi j hj=>?_⟩
    have hi':‖R (f i)-r‖<ε/4:=hm i ((le_max_left _ _).trans hi)
    have hj':‖R (f j)-r‖<ε/4:=hm j ((le_max_left _ _).trans hj)
    have hi'':‖G (f i)-g‖<ε/4:=hn i ((le_max_right _ _).trans hi)
    have hj'':‖G (f j)-g‖<ε/4:=hn j ((le_max_right _ _).trans hj)
    have hdist:X (f i-f j)≤ε:=by unfold X;rw [map_sub,map_sub,show R (f i)-R (f j)=(R (f i)-r)-(R (f j)-r) by abel,show G (f i)-G (f j)=(G (f i)-g)-(G (f j)-g) by abel];linarith [norm_sub_le (R (f i)-r) (R (f j)-r),norm_sub_le (G (f i)-g) (G (f j)-g)]
    exact ⟨hdist,hdist⟩
  have hBound (i:ℕ) (I:Finset ℕ) (a b:V):(∑m∈I,‖D i m a b‖)≤√(K*L).toReal*X a*X b:=by
    have h:=hKb (U a) (U b) (fun n=>actualCloudDegreeLpHomogeneous _ _) (fun n=>actualCloudDegreeLpHomogeneous _ _) (hfin a) (hfin b) (hLow a) i I
    change ENNReal.ofReal ((∑m∈I,‖D i m a b‖)^2)≤K*(actualPalmCommonGraphE a.1.1+actualPalmOrdinaryGraphLow axis rev γ c C a.1.1)*actualPalmCommonGraphE b.1.1 at h
    have H:=h.trans (mul_le_mul' (mul_le_mul_left' (hLb a) K) (hE b))
    have H':ENNReal.ofReal ((∑m∈I,‖D i m a b‖)^2)≤(K*L)*ENNReal.ofReal ((X a)^2)*ENNReal.ofReal ((X b)^2):=H.trans_eq (by change K*(L*ENNReal.ofReal ((X a)^2))*ENNReal.ofReal ((X b)^2)=_;ring)
    have hh:=ENNReal.toReal_mono (by finiteness) H'
    rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (sq_nonneg _)] at hh
    apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _=>norm_nonneg _) (by positivity)).1
    rw [mul_pow,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
    exact hh
  have hU (a b:V) (n:ℕ):U (a-b) n=U a n-U b n:=actualBallisticDegreeRestrictionSub _ _ _
  have hF (i n:ℕ) (hn:0<n) (a b:V):F i n (U (a-b) n)=F i n (U a n)-F i n (U b n):=by
    rw [hU];unfold F;rw [actualDegreeCutoffPackPos n hn,actualDegreeCutoffPackPos n hn,actualDegreeCutoffPackPos n hn]
    apply actualFixedCutoffLpSub
  have hL (i k:ℕ) (a b d:V):D i k (a-b) d=D i k a d-D i k b d:=by
    unfold D Q;rw [hF i (k+1) (by omega),hU];simp_rw [actualOrdinaryPinDeltaPairInner,map_sub,inner_sub_right];ring
  have hR (i k:ℕ) (a b d:V):D i k a (b-d)=D i k a b-D i k a d:=by
    unfold D Q;rw [hF i (k+2) (by omega),hU];simp_rw [actualOrdinaryPinDeltaPairInner,map_sub,inner_sub_left];ring
  have hlim (j:ℕ):ActualCutoffNormVanishing (fun i k=>D i k (f j) (f j)):=by
    exact actualOrdinaryPinRaiseGlobalStrongFromLow a b hab axis rev χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 M1 M2 γ c C hM1 hM2 hLip1 hLip2 hγ hγ1 hc hC (U (f j)) (fun n=>actualCloudDegreeLpHomogeneous _ _) (hfin (f j)) (hLow (f j))
  exact actualUniformMixedCutoffDensity D hL hR X X √(K*L).toReal B (Real.sqrt_nonneg _) hB hX hX hBound f hXB hXB hCauchy hlim

#print axioms actualPalmOrdinaryCompletedUniformCutoff
end
end ASEPTwoPin
