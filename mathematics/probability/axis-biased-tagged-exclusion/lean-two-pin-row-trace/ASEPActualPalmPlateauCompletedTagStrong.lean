import ASEPActualPalmPlateauTagGraphUniform
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualEnergyExtensionStrongDensityUniform {M H E:Type*} [AddCommGroup M] [Module ℂ M]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G:M→ₗ[ℂ] H) (R:(LinearMap.range G).topologicalClosure→L[ℂ] E)
    (T:ℕ→(LinearMap.range G).topologicalClosure→L[ℂ] E)
    (K:ℝ) (hK:0≤K) (hT:∀i u,‖T i u-R u‖≤K*‖u‖)
    (hlim:∀m,Tendsto (fun i=>T i ⟨G m,(LinearMap.range G).le_topologicalClosure ⟨m,rfl⟩⟩) atTop
      (𝓝 (R ⟨G m,(LinearMap.range G).le_topologicalClosure ⟨m,rfl⟩⟩))):
    ∀u,Tendsto (fun i=>T i u) atTop (𝓝 (R u)):=by
  intro u
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ:=ε/(2*(K+1))
  have hδ:0<δ:=by unfold δ;positivity
  have hu:u.1∈closure (LinearMap.range G:Set H):=by rw [←Submodule.topologicalClosure_coe];exact u.2
  obtain ⟨w,hw,hd⟩:=Metric.mem_closure_iff.mp hu δ hδ
  obtain ⟨m,hm⟩:=hw
  let v:(LinearMap.range G).topologicalClosure:=⟨G m,(LinearMap.range G).le_topologicalClosure ⟨m,rfl⟩⟩
  have huv:‖u-v‖<δ:=by change ‖u.1-G m‖<δ;rw [hm,←dist_eq_norm];exact hd
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp (hlim m) (ε/2) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  have hB:‖T n (u-v)-R (u-v)‖<ε/2:=by
    apply (hT n _).trans_lt
    have h1:K*‖u-v‖≤K*δ:=mul_le_mul_of_nonneg_left huv.le hK
    apply h1.trans_lt
    unfold δ
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  have hV:‖T n v-R v‖<ε/2:=by rw [←dist_eq_norm];exact hN n hn
  rw [dist_eq_norm,show T n u-R u=(T n (u-v)-R (u-v))+(T n v-R v) by rw [map_sub,map_sub];abel]
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem actualPalmCompletedPlateauTagStrong (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (M1 M2:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|) (hχ1:χ1 0=1) (hχ2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hhigh:∀n,C*actualVacancyCutoffDelta γ c n≤r n)
    (J:ℕ→actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos→L[ℂ] (actualPalmCylinderGraph ρ p).topologicalClosure)
    (he:∀i a ha n hn,actualCloudDegreeLpRestriction (J i ⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a ha⟩).1.1 n=
      actualFixedCutoffLp n hn (actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n)
        (actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n)
        (actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n) a.1)
    (k:Fin 4):
    ∀u,Tendsto (fun i=>actualPalmTagArrowRestriction k (actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (J i u))) atTop
      (𝓝 (actualPalmTagArrowRestriction k u.1)):=by
  obtain ⟨K,hK⟩:=actualPalmPlateauTagGraphUniform ρ hρ hρ1 p hp hpos hx hy χ1 χ2 hm1 hm2 M1 M2 hM1 hM2 hLip1 hLip2 hb1 hb2 γ c C hγ hγ1 hc hC r hr hrtail hhigh k
  let S:=actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos
  let G:=actualPalmArrowGradientLinear ρ hρ hρ1 p hp hpos
  let R:S→L[ℂ] GlobalCloudL2:=(actualPalmTagArrowRestriction k).comp (S.subtype.mkContinuous 1 (by intro u;simp))
  let T:ℕ→S→L[ℂ] GlobalCloudL2:=fun i=>(actualPalmTagArrowRestriction k).comp ((actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos).comp (J i))
  have hTb:∀i u,‖T i u-R u‖≤max K 0*‖u‖:=by
    intro i
    let U: S→L[ℂ] (GlobalCloudL2×S):=(T i-R).prod (ContinuousLinearMap.id ℂ S)
    let A:Set (GlobalCloudL2×S):={v|‖v.1‖≤max K 0*‖v.2‖}
    have hA:IsClosed A:=isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm)
    suffices h:∀u:S,U u∈A from h
    apply actualEnergyExtensionClosedProperty G U A hA
    intro a
    let v:S:=⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a.1 a.2,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a.1 a.2⟩
    let b:=fun i=>(J i v).1
    let hb':∀i,b i∈(actualPalmCylinderGraph ρ p).topologicalClosure:=fun i=>(J i v).2
    change ‖actualPalmTagArrowRestriction k (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos (b i) (hb' i))-actualPalmTagArrowRestriction k v.1‖≤max K 0*‖v.1‖
    exact (hK a.1 a.2 b hb' (fun i n hn=>he i a.1 a.2 n hn) i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  exact actualEnergyExtensionStrongDensityUniform G R T (max K 0) (le_max_right _ _) hTb (fun a=>actualPalmPlateauTagGraphStrong ρ hρ hρ1 p hp hpos hx hy χ1 χ2 h1 h2 hm1 hm2 M1 M2 hM1 hM2 hLip1 hLip2 hχ1 hχ2 hb1 hb2 γ c C hγ hγ1 hc hC r hr hrtail hhigh a.1 a.2 (fun i=>(J i ⟨G a,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a.1 a.2⟩).1) (fun i=>(J i ⟨G a,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a.1 a.2⟩).2) (fun i n hn=>he i a.1 a.2 n hn) k)

#print axioms actualEnergyExtensionStrongDensityUniform
#print axioms actualPalmCompletedPlateauTagStrong
end
end ASEPTwoPin
