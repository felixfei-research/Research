import ASEPActualPalmCutGlobalMixedBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmCutCompletedUniformCutoff (ρ c γ C:ℝ) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hC:0<C)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (tag:TaggedShiftKind) (htag:tag=.horizontalForward∨tag=.verticalForward)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (M1 M2:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (r:ActualGlobalReferenceArrowL2) (hr:Tendsto (fun i=>actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (f i)) atTop (𝓝 r))
:
    let P:=fun i n:ℕ=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let F:=fun i n=>actualDegreeCutoffPack n (P i n) (actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n) (actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n)
    let u:=fun j n=>actualCloudDegreeLpRestriction (f j).1.1 n
    ∀ε:ℝ,0<ε→∃N:ℕ,∀i≥N,∀j≥N,∀I:Finset ℕ,
      (∑k∈I,‖actualPalmCutRaiseForm tag (u j (k+1)) (F i (k+2) (u j (k+2)))-
        actualPalmCutRaiseForm tag (F i (k+1) (u j (k+1))) (u j (k+2))‖)≤ε:=by
  intro P F u
  let V:=(actualPalmCylinderGraph ρ p).topologicalClosure
  let U:=fun (a:V) n=>actualCloudDegreeLpRestriction a.1.1 n
  let D:=fun (i k:ℕ) (a b:V)=>actualPalmCutRaiseForm tag (U a (k+1)) (F i (k+2) (U b (k+2)))-
        actualPalmCutRaiseForm tag (F i (k+1) (U a (k+1))) (U b (k+2))

  obtain ⟨K,hK,hKb⟩:=actualPalmCutGlobalMixedBound tag htag χ1 χ2 hm1 hm2 hb1 hb2 M1 M2 γ c C hM1 hM2 hLip1 hLip2 hγ hγ1 hc hC
  let G:=actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy
  let X:=fun a:V=>‖G a‖
  have hE (a:V):actualPalmCommonGraphE a.1.1=ENNReal.ofReal (X a)^2:=by
    have h:=actualPalmCommonGraphEReferenceNorm ρ hρ hρ1 p hp hpos hx hy a
    rw [h]
    exact (ENNReal.ofReal_pow (norm_nonneg _) 2)
  have hfin (a:V):(∑'n,complexExchangeEnergy n (U a n))≠⊤:=(actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a.1 a.2).1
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
  have hBound (i:ℕ) (I:Finset ℕ) (a b:V):(∑k∈I,‖D i k a b‖)≤√K.toReal*X a*X b:=by
    have h:=hKb (U a) (U b) (fun n=>actualCloudDegreeLpHomogeneous _ _) (fun n=>actualCloudDegreeLpHomogeneous _ _) (hfin a) (hfin b) i I
    change ENNReal.ofReal ((∑k∈I,‖D i k a b‖)^2)≤K*actualPalmCommonGraphE a.1.1*actualPalmCommonGraphE b.1.1 at h
    have hh:=ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK (hfin a)) (hfin b)) h
    change (ENNReal.ofReal ((∑k∈I,‖D i k a b‖)^2)).toReal≤(K*actualPalmCommonGraphE a.1.1*actualPalmCommonGraphE b.1.1).toReal at hh
    rw [hE,hE,ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_pow,ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_ofReal (norm_nonneg _)] at hh
    apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _=>norm_nonneg _) (by unfold X;positivity)).1
    rw [mul_pow,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
    exact hh
  have hU (a b:V) (n:ℕ):U (a-b) n=U a n-U b n:=actualBallisticDegreeRestrictionSub _ _ _
  have hF (i n:ℕ) (hn:0<n) (a b:V):F i n (U (a-b) n)=F i n (U a n)-F i n (U b n):=by
    rw [hU];unfold F;rw [actualDegreeCutoffPackPos n hn,actualDegreeCutoffPackPos n hn,actualDegreeCutoffPackPos n hn]
    apply actualFixedCutoffLpSub
  have hL (i k:ℕ) (a b d:V):D i k (a-b) d=D i k a d-D i k b d:=by
    unfold D;rw [hF i (k+1) (by omega),hU];rw [actualPalmCutRaiseFormSubLeft,actualPalmCutRaiseFormSubLeft];ring
  have hR (i k:ℕ) (a b d:V):D i k a (b-d)=D i k a b-D i k a d:=by
    unfold D;rw [hF i (k+2) (by omega),hU];rw [actualPalmCutRaiseFormSubRight,actualPalmCutRaiseFormSubRight];ring
  have hlim (j:ℕ):ActualCutoffNormVanishing (fun i k=>D i k (f j) (f j)):=by
    exact actualPalmCutRaisingGlobalSummable tag htag χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 M1 M2 γ c C hM1 hM2 hLip1 hLip2 hγ hγ1 hc hC (U (f j)) (fun n=>actualCloudDegreeLpHomogeneous _ _) (hfin (f j))
  exact actualUniformMixedCutoffDensity D hL hR X X √K.toReal B (Real.sqrt_nonneg _) hB (fun _=>norm_nonneg _) (fun _=>norm_nonneg _) hBound f hXB hXB hCauchy hlim

#print axioms actualPalmCutCompletedUniformCutoff
end
end ASEPTwoPin
