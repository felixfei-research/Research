import ASEPActualPalmCompletedPackedSquaredStrip
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)):=⟨by norm_num⟩
local instance (priority:=10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 5000000

theorem actualPalmWholeCompletedUniformSquaredCutoff (T q α ρ c γ C:ℝ)
    (hT:1≤T) (hq:0≤q) (hα:0<α) (hα1:α<1) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hC:0<C) (hC1:C≤1)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (M1 M2:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (r:ActualGlobalReferenceArrowL2) (hr:Tendsto (fun i=>actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (f i)) atTop (𝓝 r))
    (g:ActualPalmArrowL2) (hg:Tendsto (fun i=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (f i)) atTop (𝓝 g))
    (Zstar:ℝ≥0∞) (hZstar:Zstar≠⊤)
    (hZ:∀i (μ:ℝ)(hμ:0<μ),
      let t:=fun n:ℕ=>T*((n:ℝ)+1)
      let w:=fun n:ℕ=>((n:ℝ)+1)^(-q)
      let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [t];linarith [show 0≤(n:ℝ) by positivity]
      (∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) μ (t (k+1)) (w (k+1)) α ρ 8 hμ (ht (k+1)) (actualPalmTaggedVelocity p) (actualCloudDegreeLpRestriction (f i).1.1 (k+1)))≤Zstar)
    (m:ℕ→ℕ) (hdeg:∀j,actualDegreeAtMost (m j) (f j).1.1)
    (hgraph:∀j,(f j).1∈(actualPalmDegreeGraph ρ p (m j)).topologicalClosure):
    let P:=fun i n:ℕ=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let hP:=fun i n=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n
    let hB:=fun i n=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n
    let Q:=fun i=>actualPackedCutoffLp (P i) (hP i) (hB i)
    let W:=fun i j=>Q i (Q i (f j).1.1)
    let hW:=fun i j=>actualPackedCutoffLpDegreeAtMost (P i) (hP i) (hB i) _ (m j)
      (actualPackedCutoffLpDegreeAtMost (P i) (hP i) (hB i) _ (m j) (hdeg j))
    let a:=fun i j=>(W i j,actualPalmFiniteDegreeGeneratorChoice ρ hρ hρ1 p hp hpos (m j) (W i j) (hW i j))
    ∀ε:ℝ,0<ε→∃N:ℕ,∀i≥N,∀j≥N,|(actualPalmGraphSkewPair (f j).1 (a i j)).re|≤ε:=by
  intro P hP hB Q W hW a
  let F:=fun i n=>actualDegreeCutoffPack n (P i n) (hP i n) (hB i n)
  let u:=fun j n=>actualCloudDegreeLpRestriction (f j).1.1 n
  let w:=fun i j n=>F i n (F i n (u j n))
  let V:=actualPalmTaggedVelocity p
  let D:=fun i j k=>actualPalmNonStripRaisingPair ρ p (u j (k+1)) (w i j (k+2))-
      actualPalmNonStripRaisingPair ρ p (w i j (k+1)) (u j (k+2))
  let S:=fun i j k=>((actualPalmSameDegreeNonStripRemainder ρ p (k+1) (w i j (k+1)) (u j (k+1))).re:ℂ)
  have hD:ActualDoubleUniformCutoffVanishing D:=actualPalmNonStripCompletedUniformSquaredCutoff T q α ρ c γ C hT hq hα hα1 hc hγ hγ1 hC hρ hρ1 p hp hpos hx hy χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 M1 M2 hM1 hM2 hLip1 hLip2 f r hr g hg Zstar hZstar hZ
  have hS:ActualDoubleUniformCutoffVanishing S:=actualPalmSameDegreeCompletedUniformSquaredCutoff ρ c γ C hc hγ hγ1 hC hC1 hρ hρ1 p hp hpos hx hy χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 f r hr
  have hlim:∀n,∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>P i n z) atTop (𝓝 1):=by
    intro n
    filter_upwards [actualCutoffTorusSymbol_tendsto_ae χ1 χ2 h1 h2 hz1 hz2 γ c C n] with z hz
    exact hz.comp (tendsto_add_atTop_nat 1)
  have H:=actualPalmStripCompletedUniformSquaredCutoff ρ hρ hρ1 p hp hpos hx hy P hP hB hlim f r hr
  have hw (i j n:ℕ):actualCloudDegreeLpRestriction (W i j) n=w i j n:=by
    unfold W Q w F u
    rw [actualPackedCutoffLpDegreeRestriction,actualPackedCutoffLpDegreeRestriction]
  have hWh (i j n:ℕ):∀B,B.card≠n→w i j n B=0:=by rw [←hw];exact actualCloudDegreeLpHomogeneous _ _
  have hρ2:0<2*ρ:=by positivity
  intro ε hε
  obtain ⟨N,hN⟩:=hS (ε/3) (by positivity)
  obtain ⟨L,hL⟩:=hD (ε/3*(2*ρ)) (by positivity)
  obtain ⟨R,hR⟩:=H (ε/(3*(|V 1/2|+1))) (by positivity)
  refine ⟨max (max N L) R,fun i hi j hj=>?_⟩
  have hga:(a i j)∈(actualPalmDegreeGraph ρ p (m j)).topologicalClosure:=actualPalmFiniteDegreeGeneratorChoiceGraph _ _ _ _ _ _ _ _ _
  have hex:=actualPalmWholeNonStripGraphRemainderExact ρ hρ hρ1 p hp hpos (m j) (0,0) (f j).1 (a i j) (hgraph j) hga (hdeg j) (hW i j)
  dsimp only at hex
  simp_rw [show (a i j).1=W i j from rfl,hw] at hex
  have hdr:(inner ℂ (f j).1.1 (actualPalmMergedDriftCLM ρ V (W i j))).re=0:=
    actualPalmMergedDriftPackedSquaredZero ρ V (m j) (P i) (hP i) (hB i) (f j).1.1 (hdeg j)
  have hE:actualGlobalReferenceExchangeEnergy (f j).1.1≠⊤:=actualPalmGlobalReferenceFiniteDegreeFinite (m j) _ (hdeg j)
  have hEW:actualGlobalReferenceExchangeEnergy (W i j)≠⊤:=actualPalmGlobalReferenceFiniteDegreeFinite (m j) _ (hW i j)
  have hc:|(actualStripCyclePair ρ hρ.le hρ1.le (f j).1.1 (W i j)).re|≤ε/(3*(|V 1/2|+1)):=by
    rw [actualStripCyclePairConj _ _ _ _ _ hE hEW,Complex.neg_re,abs_neg,Complex.star_def,Complex.conj_re]
    exact hR i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
  have h1:(∑k∈Finset.range (m j),|(actualPalmSameDegreeNonStripRemainder ρ p (k+1) (w i j (k+1)) (u j (k+1))).re|)≤ε/3:=by
    simpa [S,Complex.norm_real,Real.norm_eq_abs] using hN i ((le_max_left _ _).trans ((le_max_left _ _).trans hi)) j ((le_max_left _ _).trans ((le_max_left _ _).trans hj)) (Finset.range (m j))
  let A:=fun k=>actualPalmAdjacentNonStripForm ρ p (0,0) (k+1) (w i j (k+1)) (u j (k+2))
    -star (actualPalmAdjacentNonStripForm ρ p (0,0) (k+1) (u j (k+1)) (w i j (k+2)))
  have heA (k:ℕ):|(A k).re|≤‖D i j k‖/(2*ρ):=by
    have hA:=actualPalmAdjacentNonStripRaiseExact ρ hρ p (k+1) (w i j (k+1)) (u j (k+2)) (hWh _ _ _) (actualCloudDegreeLpHomogeneous _ _)
    have hB0:=actualPalmAdjacentNonStripRaiseExact ρ hρ p (k+1) (u j (k+1)) (w i j (k+2)) (actualCloudDegreeLpHomogeneous _ _) (hWh _ _ _)
    have he:(D i j k).re= -(2*ρ)*(A k).re:=by
      unfold D A
      rw [hA,hB0]
      simp [Complex.mul_re,Complex.sub_re,Complex.star_def,Complex.conj_re]
      ring
    apply (le_div_iff₀ hρ2).2
    have hh:=Complex.abs_re_le_norm (D i j k)
    rw [he,abs_mul,abs_neg,abs_of_pos hρ2] at hh
    simpa [mul_comm] using hh
  have h2:(∑k∈Finset.range (m j-1),|(A k).re|)≤ε/3:=by
    calc
      _≤∑k∈Finset.range (m j-1),‖D i j k‖/(2*ρ):=Finset.sum_le_sum fun k _=>heA k
      _≤ε/3:=by
        rw [←Finset.sum_div,div_le_iff₀ hρ2]
        exact hL i ((le_max_right _ _).trans ((le_max_left _ _).trans hi)) j ((le_max_right _ _).trans ((le_max_left _ _).trans hj)) (Finset.range (m j-1))
  have h3:|V 1/2*(actualStripCyclePair ρ hρ.le hρ1.le (f j).1.1 (W i j)).re|≤ε/3:=by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans
    have ht:0<3*(|V 1/2|+1):=by positivity
    rw [←mul_div_assoc,div_le_iff₀ ht]
    nlinarith
  have hre:=congrArg Complex.re hex
  unfold actualPalmNonStripGraphPair at hre
  change (actualPalmGraphSkewPair (f j).1 (a i j)-inner ℂ (f j).1.1 (actualPalmMergedDriftCLM ρ V (W i j))
    -((V 1:ℝ):ℂ)/2*actualStripCyclePair ρ hρ.le hρ1.le (f j).1.1 (W i j)).re=
    ((∑k∈Finset.range (m j),actualPalmSameDegreeNonStripRemainder ρ p (k+1) (w i j (k+1)) (u j (k+1)))+
      ∑k∈Finset.range (m j-1),A k).re at hre
  have hscale:(((V 1:ℝ):ℂ)/2:ℂ)=((V 1/2:ℝ):ℂ):=by push_cast;rfl
  rw [hscale,Complex.sub_re,Complex.sub_re,hdr,sub_zero,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re] at hre
  have hs1:((∑k∈Finset.range (m j),actualPalmSameDegreeNonStripRemainder ρ p (k+1) (w i j (k+1)) (u j (k+1))):ℂ).re=
    ∑k∈Finset.range (m j),(actualPalmSameDegreeNonStripRemainder ρ p (k+1) (w i j (k+1)) (u j (k+1))).re:=map_sum Complex.reCLM _ _
  have hs2:((∑k∈Finset.range (m j-1),A k):ℂ).re=∑k∈Finset.range (m j-1),(A k).re:=map_sum Complex.reCLM _ _
  rw [hs1,hs2] at hre
  have hh: (actualPalmGraphSkewPair (f j).1 (a i j)).re=
    (∑k∈Finset.range (m j),(actualPalmSameDegreeNonStripRemainder ρ p (k+1) (w i j (k+1)) (u j (k+1))).re)+
    (∑k∈Finset.range (m j-1),(A k).re)+V 1/2*(actualStripCyclePair ρ hρ.le hρ1.le (f j).1.1 (W i j)).re:=by linarith
  rw [hh]
  apply (abs_add_le _ _).trans
  linarith [abs_add_le (∑k∈Finset.range (m j),(actualPalmSameDegreeNonStripRemainder ρ p (k+1) (w i j (k+1)) (u j (k+1))).re) (∑k∈Finset.range (m j-1),(A k).re),
     Finset.abs_sum_le_sum_abs (fun k=>(actualPalmSameDegreeNonStripRemainder ρ p (k+1) (w i j (k+1)) (u j (k+1))).re) (Finset.range (m j)),
     Finset.abs_sum_le_sum_abs (fun k=>(A k).re) (Finset.range (m j-1))]

#print axioms actualPalmWholeCompletedUniformSquaredCutoff
end
end ASEPTwoPin
