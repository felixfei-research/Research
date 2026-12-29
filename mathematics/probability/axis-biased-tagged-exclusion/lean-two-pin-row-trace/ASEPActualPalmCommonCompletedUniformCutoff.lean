import ASEPActualPalmCommonGraphControlCauchy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmCommonCompletedUniformCutoff (T q α ρ c γ C:ℝ)
    (hT:1≤T) (hq:0≤q) (hα:0<α) (hα1:α<1) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hC:0<C)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (v:Fin 2→ℝ) (z:Site)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (M1 M2:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (r:ActualGlobalReferenceArrowL2) (hr:Tendsto (fun i=>actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (f i)) atTop (𝓝 r))
    (Zstar:ℝ≥0∞) (hZstar:Zstar≠⊤)
    (hZ:∀i (μ:ℝ)(hμ:0<μ),
      let t:=fun n:ℕ=>T*((n:ℝ)+1)
      let w:=fun n:ℕ=>((n:ℝ)+1)^(-q)
      let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [t];linarith [show 0≤(n:ℝ) by positivity]
      (∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) μ (t (k+1)) (w (k+1)) α ρ 8 hμ (ht (k+1)) v (actualCloudDegreeLpRestriction (f i).1.1 (k+1)))≤Zstar):
    let P:=fun i n:ℕ=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let F:=fun i n=>actualDegreeCutoffPack n (P i n) (actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n) (actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n)
    let u:=fun j n=>actualCloudDegreeLpRestriction (f j).1.1 n
    ∀ε:ℝ,0<ε→∃N:ℕ,∀i≥N,∀j≥N,∀I:Finset ℕ,
      (∑k∈I,‖actualPalmMergedPinPair ρ v z (u j (k+1)) (F i (k+2) (u j (k+2)))-
        actualPalmMergedPinPair ρ v z (F i (k+1) (u j (k+1))) (u j (k+2))‖)≤ε:=by
  intro P F u
  let V:=(actualPalmCylinderGraph ρ p).topologicalClosure
  let U:=fun (a:V) n=>actualCloudDegreeLpRestriction a.1.1 n
  let D:=fun (i k:ℕ) (a b:V)=>actualPalmMergedPinPair ρ v z (U a (k+1)) (F i (k+2) (U b (k+2)))-
        actualPalmMergedPinPair ρ v z (F i (k+1) (U a (k+1))) (U b (k+2))
  obtain ⟨N,K,hK,hKb⟩:=actualPalmCommonPinGlobalMixedBound ρ v z χ1 χ2 hm1 hm2 hb1 hb2 M1 M2 γ c C hM1 hM2 hLip1 hLip2 hγ hγ1 hc hC
  let X:=fun a:V=>√(actualPalmCommonGraphX ρ γ c C v N a.1.1).toReal
  let Y:=fun a:V=>√(actualPalmCommonGraphE a.1.1).toReal
  obtain ⟨⟨B,hB,hXB,hYB⟩,hCauchy⟩:=actualPalmCommonGraphControlSequence T q α ρ c γ C hT hq hα hα1 hc hγ hγ1 hC hρ hρ1 p hp hpos hx hy v N f r hr Zstar hZstar hZ
  have hfin (a:V):=actualPalmCommonGraphControlFinite T q α ρ c γ C hT hq hα hα1 hc hγ hγ1 hC hρ hρ1 p hp hpos hx hy v a
  have hXfin (a:V):actualPalmCommonGraphX ρ γ c C v N a.1.1≠⊤:=by
    unfold actualPalmCommonGraphX actualPalmCommonGraphE
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨(hfin a).1,(hfin a).2.1⟩,ENNReal.sum_ne_top.mpr (fun k _=>(hfin a).2.2 k)⟩
  have hBound (i:ℕ) (I:Finset ℕ) (a b:V):(∑k∈I,‖D i k a b‖)≤√K.toReal*X a*Y b:=by
    have h:=hKb (U a) (U b) (fun n=>actualCloudDegreeLpHomogeneous _ _) (fun n=>actualCloudDegreeLpHomogeneous _ _) (hfin a).1 (hfin b).1 (hfin a).2.1 (hfin a).2.2 i I
    change ENNReal.ofReal ((∑k∈I,‖D i k a b‖)^2)≤K*actualPalmCommonGraphX ρ γ c C v N a.1.1*actualPalmCommonGraphE b.1.1 at h
    have hh:=ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK (hXfin a)) (hfin b).1) h
    rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_mul] at hh
    unfold X Y
    have hsq:(√K.toReal*√(actualPalmCommonGraphX ρ γ c C v N a.1.1).toReal*√(actualPalmCommonGraphE b.1.1).toReal)^2=K.toReal*(actualPalmCommonGraphX ρ γ c C v N a.1.1).toReal*(actualPalmCommonGraphE b.1.1).toReal:=by rw [mul_pow,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg,Real.sq_sqrt ENNReal.toReal_nonneg,Real.sq_sqrt ENNReal.toReal_nonneg]
    change (∑k∈I,‖D i k a b‖)^2≤K.toReal*(actualPalmCommonGraphX ρ γ c C v N a.1.1).toReal*(actualPalmCommonGraphE b.1.1).toReal at hh
    rw [←hsq] at hh
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _=>norm_nonneg _) (by positivity)).1 hh
  have hU (a b:V) (n:ℕ):U (a-b) n=U a n-U b n:=actualBallisticDegreeRestrictionSub _ _ _
  have hF (i n:ℕ) (hn:0<n) (a b:V):F i n (U (a-b) n)=F i n (U a n)-F i n (U b n):=by
    rw [hU];unfold F;rw [actualDegreeCutoffPackPos n hn,actualDegreeCutoffPackPos n hn,actualDegreeCutoffPackPos n hn]
    apply actualFixedCutoffLpSub
  have hL (i k:ℕ) (a b d:V):D i k (a-b) d=D i k a d-D i k b d:=by
    unfold D;rw [hF i (k+1) (by omega),hU,actualPalmMergedPinPairSubLeft,actualPalmMergedPinPairSubLeft];ring
  have hR (i k:ℕ) (a b d:V):D i k a (b-d)=D i k a b-D i k a d:=by
    unfold D;rw [hF i (k+2) (by omega),hU,actualPalmMergedPinPairSubRight,actualPalmMergedPinPairSubRight];ring
  have hlim (j:ℕ):ActualCutoffNormVanishing (fun i k=>D i k (f j) (f j)):=by
    have h:=actualPalmCommonPinGlobalStrong ρ v z χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 M1 M2 γ c C hM1 hM2 hLip1 hLip2 hγ hγ1 hc hC 1 T q α (by norm_num) hT hα hα1 (U (f j)) (fun n=>actualCloudDegreeLpHomogeneous _ _) (hfin (f j)).1
    have hAZ:=actualPalmClosedGraphPositiveMassAZFinite 1 T q α ρ (by norm_num) hT hq hα.le hρ hρ1 p hp hpos hx hy v (f j).1 (f j).2 (fun n=>√(C*actualVacancyCutoffDelta γ c (n+1)))
    exact h hAZ.1 hAZ.2
  exact actualUniformMixedCutoffDensity D hL hR X Y √K.toReal B (Real.sqrt_nonneg _) hB (fun _=>Real.sqrt_nonneg _) (fun _=>Real.sqrt_nonneg _) hBound f hXB hYB hCauchy hlim

#print axioms actualPalmCommonCompletedUniformCutoff
end
end ASEPTwoPin
