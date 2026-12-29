import ASEPActualPalmSquaredLiftFirst
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 12000000
theorem actualPalmWeakClusterEnergyEquality (T q α ρ c γ C B:ℝ)
    (hT:1≤T) (hq:4≤q) (hα:0<α) (hα1:α<1) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hC:0<C) (hC1:C≤1) (hB:0≤B)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (hTC:∀k:ℕ,actualPalmReferenceUpperConstant p*((k+2:ℕ):ℝ≥0∞)≤ENNReal.ofReal (T*((k:ℝ)+2)/4))
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (M1 M2:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (A:ℝ) (hA:0<A) (hstop:∀t≥A,χ2 t=0)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hhigh:∀n,C*actualVacancyCutoffDelta γ c n≤r n)
    (source:GlobalCloudL2)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g))
    (lam:ℕ→ℝ) (hlam:∀i,0<lam i) (hl:Tendsto lam atTop (𝓝 0))
    (u:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos)
    (hu:∀v:ActualPalmArrowL2,Tendsto (fun i=>inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos
        (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam i) (hlam i) source)
        (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam i) (hlam i) source).1)) atTop (𝓝 (inner ℂ v u.1)))
    (v:ActualPalmArrowL2)
    (hv:∀g:GlobalCloudL2×GlobalCloudL2,∀hg:g∈(actualPalmCylinderGraph ρ p).topologicalClosure,
      inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos g hg)=inner ℂ source g.1):
    (inner ℂ v u.1).re=‖u.1‖^2/2:=by
  obtain ⟨R,N,J,hR,hJ,hdeg,h0,hCon,hRef,hTrue⟩:=actualPalmCompletedPlateauTrueStrong ρ hρ hρ1 p hp hpos hx hy χ1 χ2 h1 h2 hz1 hz2 hm1 hm2 M1 M2 hM1 hM2 hLip1 hLip2 hb1 hb2 A hA hstop γ c C hγ hγ1 hc hC r hr hrtail hhigh
  let χ1' := fun x=>χ1 x^2
  let χ2' := fun x=>χ2 x^2
  have hb1':∀x,0≤χ1' x∧χ1' x≤1:=fun x=>⟨sq_nonneg _,by unfold χ1';nlinarith [(hb1 x).1,(hb1 x).2,mul_nonneg (hb1 x).1 (sub_nonneg.mpr (hb1 x).2)]⟩
  have hb2':∀x,0≤χ2' x∧χ2' x≤1:=fun x=>⟨sq_nonneg _,by unfold χ2';nlinarith [(hb2 x).1,(hb2 x).2,mul_nonneg (hb2 x).1 (sub_nonneg.mpr (hb2 x).2)]⟩
  have hm1':Measurable χ1':=hm1.pow_const 2
  have hm2':Measurable χ2':=hm2.pow_const 2
  obtain ⟨R',N',K,hR',hK,hdeg',h0',hCon',hRef',hTrue'⟩:=actualPalmCompletedPlateauTrueStrong ρ hρ hρ1 p hp hpos hx hy χ1' χ2' (h1.pow 2) (h2.pow 2) (by simp [χ1',hz1]) (by simp [χ2',hz2]) hm1' hm2' (2*M1) (2*M2) (by positivity) (by positivity) (actualCutoffSquaredLip χ1 hb1 M1 hM1 hLip1) (actualCutoffSquaredLip χ2 hb2 M2 hM2 hLip2) hb1' hb2' A hA (fun t ht=>by simp [χ2',hstop t ht]) γ c C hγ hγ1 hc hC r hr hrtail hhigh
  let f:=fun j=>J j u
  let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
  let U:ℕ→actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos:=fun j=>⟨G (f j),actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos (f j).1 (f j).2⟩
  let a:=fun i j=>K i (U j)
  let b:=fun i=>K i u
  let P:=fun i n:ℕ=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
  let hP:=fun i n=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n
  let hPb:=fun i n=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n
  let W:=fun i j=>actualPackedCutoffLp (P i) (hP i) (hPb i) (actualPackedCutoffLp (P i) (hP i) (hPb i) (f j).1.1)
  have hU:Tendsto U atTop (𝓝 u):=tendsto_subtype_rng.mpr (hTrue u)
  have hAs(i:ℕ):Tendsto (a i) atTop (𝓝 (b i)):=( (K i).continuous.tendsto u).comp hU
  have hFirst(i j:ℕ):(a i j).1.1=W i j:=actualPalmPackedSquaredLiftFirst ρ hρ hρ1 p hp hpos (P i) _ (hP i) (hPb i) _ _ (fun n z=>actualCutoffTorusSymbol_sq χ1 χ2 γ c C ((i+1:ℕ):ℝ) n z) (K i) (hK i) (h0' i) (f j) (h0 j u)
  obtain ⟨Z,hZpos,hZbound⟩:=actualPalmCompletedResolventCutoffUniformZ T q α ρ c γ B hT hα hα1 hq hc hγ hγ1 hB hρ hρ1 p hp hpos hx hy hTC
  let F:(actualPalmCylinderGraph ρ p).topologicalClosure→L[ℂ] GlobalCloudL2:=(ContinuousLinearMap.fst ℂ GlobalCloudL2 GlobalCloudL2).comp (actualPalmCylinderGraph ρ p).topologicalClosure.subtypeL
  have hZ:∀i (μ:ℝ)(hμ:0<μ),
      let t:=fun n:ℕ=>T*((n:ℝ)+1)
      let w:=fun n:ℕ=>((n:ℝ)+1)^(-q)
      let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [t];linarith [show 0≤(n:ℝ) by positivity]
      (∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) μ (t (k+1)) (w (k+1)) α ρ 8 hμ (ht (k+1)) (actualPalmTaggedVelocity p) (actualCloudDegreeLpRestriction (f i).1.1 (k+1)))≤ENNReal.ofReal Z:=by
    intro i μ hμ
    exact hZbound source hDual lam hlam hl u hu (P i) (hP i) (hPb i) (F.comp (J i)) (hJ i) μ hμ
  have hBgrade:=actualPalmCompletedGradeSeminormUniform T q α ρ c γ hT hα hα1 hc hγ hγ1 hρ hρ1 p hp hpos hx hy f (R u) (hRef u) (ENNReal.ofReal Z) ENNReal.ofReal_ne_top hZ
  let E:=ENNReal.ofReal (‖R u‖^2)
  have hE:∀j,actualGlobalReferenceExchangeEnergy (f j).1.1≤E:=by
    intro j
    rw [actualPalmGraphWholeReferenceEnergy ρ hρ hρ1 p hp hpos hx hy (f j)]
    exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hCon j u))
  obtain ⟨L,hL⟩:=Metric.tendsto_atTop.mp (hTrue u) 1 zero_lt_one
  let D:=1+‖u.1‖+∑j∈Finset.range L,‖G (f j)‖
  have hD:0≤D:=by unfold D;positivity
  have hDs:∀j,‖G (f j)‖≤D:=by
    intro j
    by_cases hj:L≤j
    · have h:=hL j hj
      rw [dist_eq_norm] at h
      have H:‖G (f j)‖≤‖G (f j)-u.1‖+‖u.1‖:=by simpa using norm_add_le (G (f j)-u.1) u.1
      unfold D
      have hh:0≤∑j∈Finset.range L,‖G (f j)‖:=Finset.sum_nonneg (fun j _=>norm_nonneg (G (f j)))
      linarith
    · have H:‖G (f j)‖≤∑k∈Finset.range L,‖G (f k)‖:=Finset.single_le_sum (f:=fun k=>‖G (f k)‖) (fun k _=>norm_nonneg _) (Finset.mem_range.mpr (show j<L by omega))
      unfold D;linarith [norm_nonneg u.1]
  have hTrueB:∀j,actualPalmGraphEnergy (f j).1≤D^2/2:=by
    intro j
    have h:=actualPalmArrowGradientClosedGraphExact ρ hρ hρ1 p hp hpos (f j).1 (f j).2
    change ‖G (f j)‖^2=2*actualPalmGraphEnergy (f j).1 at h
    nlinarith [(sq_le_sq₀ (norm_nonneg _) hD).2 (hDs j)]
  have hUni:=actualPalmUniformHomogeneousGeneratorTest ρ hρ hρ1 p hp hpos f N (fun j=>hdeg j u) hBgrade E ENNReal.ofReal_ne_top hE (D^2/2) (by positivity) hTrueB
  have hWeak:∀n:ℕ,0<n→∀g:GlobalCloudL2,(∀B,B.card≠n→g B=0)→
      Tendsto (fun j=>inner ℂ (actualPalmTotalShiftLaplacian g) (f j).1.2) atTop (𝓝 (-inner ℂ (actualPalmTotalShiftLaplacian g) source)):=by
    intro n hn g hg
    exact actualPalmCompletedShiftWeakEquation ρ hρ hρ1 p hp hpos hx hy lam hlam hl B hB source hDual u.1 hu f (hTrue u) n g hg (hUni n hn)
  have hWeakA(i:ℕ):Tendsto (fun j=>inner ℂ (a i j).1.1 (f j).1.2+inner ℂ (a i j).1.1 source) atTop (𝓝 0):=by
    obtain ⟨m,δ,hδ,hgap⟩:=actualCutoffFiniteGapSupport χ1 χ2 A hA hstop γ c C ((i+1:ℕ):ℝ) hγ hc hC (by positivity)
    have H:=actualPalmMovingPackedWeakTest ρ hρ hρ1 p hp hpos hx hy f u (hTrue u) (fun j=>h0 j u) source hWeak hUni (P i) (hP i) (hPb i) δ hδ
      (fun n hn z hz=>(hgap n z hn hz).2.le) m (fun n hn z=>by by_contra hz;exact (not_lt_of_ge hn.le) (hgap n z (by omega) hz).1)
    exact H.congr (fun j=>by rw [hFirst])
  have hSkew:=actualPalmWholeCompletedUniformSquaredCutoff T q α ρ c γ C hT (by linarith) hα hα1 hc hγ hγ1 hC hC1 hρ hρ1 p hp hpos hx hy χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 M1 M2 hM1 hM2 hLip1 hLip2 f (R u) (hRef u) u.1 (hTrue u) (ENNReal.ofReal Z) ENNReal.ofReal_ne_top hZ N (fun j=>hdeg j u) (fun j=>actualPalmClosedGraphFiniteDegree ρ hρ hρ1 p hp hpos (N j) (f j).1 (f j).2 (hdeg j u))
  apply actualPalmCompletedCutoffDefectIdentity ρ hρ hρ1 p hp hpos source u.1 v hv f (hTrue u) a b hAs (hTrue' u) hWeakA
  intro ε hε
  obtain ⟨M,hM⟩:=hSkew ε hε
  refine ⟨M,fun i hi j hj=>?_⟩
  let hW:=actualPackedCutoffLpDegreeAtMost (P i) (hP i) (hPb i) _ (N j) (actualPackedCutoffLpDegreeAtMost (P i) (hP i) (hPb i) _ (N j) (hdeg j u))
  let aa:GlobalCloudL2×GlobalCloudL2:=(W i j,actualPalmFiniteDegreeGeneratorChoice ρ hρ hρ1 p hp hpos (N j) (W i j) hW)
  have haa:aa∈(actualPalmDegreeGraph ρ p (N j)).topologicalClosure:=actualPalmFiniteDegreeGeneratorChoiceGraph _ _ _ _ _ _ _ _ _
  have he:(a i j).1=aa:=Prod.ext (hFirst i j) (actualPalmClosedGraphSecondUnique ρ hρ hρ1 p hp hpos (a i j).1 aa (a i j).2 (actualPalmDegreeGraphClosedSubset ρ p (N j) haa) (hFirst i j))
  rw [he]
  exact hM i hi j hj
#print axioms actualPalmWeakClusterEnergyEquality
end
end ASEPTwoPin
