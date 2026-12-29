import ASEPActualPalmMarkedKVPhysicalCylinderSelection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def actualPalmMarkedCylinderGraphVector (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    (actualPalmCylinderGraph ρ p).topologicalClosure:=
  ⟨(actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg),
   (actualPalmCylinderGraph ρ p).le_topologicalClosure (Submodule.subset_span ⟨V,g,hg,rfl⟩)⟩

theorem actualPalmTaggedKVRealCylinderArrowLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3) (k:Fin 2)
    (hv:∃i,actualPalmTaggedVelocity p i≠0)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hA:∀n,dist (actualPalmCylinderLp (V n) (g n) (hg n),actualPalmCylinderGeneratorLp ρ p (V n) (g n) (hg n))
        (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (actualPalmMarkedKVMass n) (actualPalmMarkedKVMassPositive n) (actualPalmTaggedDriftCloud ρ p k))<
         (actualPalmMarkedKVMass n)^2):
    ∃u:ActualPalmArrowL2,
      Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u):=by
  obtain ⟨u,hm,hu⟩:=actualPalmTaggedDriftFullKV ρ hρ hρ1 p hp hpos hx hy k hv
  let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
  let a:=fun n=>actualPalmPhysicalResolventGraphAllMass ρ hρ hρ1 p hp hpos (actualPalmTaggedDriftCloud ρ p k) (actualPalmMarkedKVMass n)
  let q:=fun n=>actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n)
  have hD:∀n,‖q n-a n‖<(actualPalmMarkedKVMass n)^2:=by
    intro n
    have he:(a n).1=actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (actualPalmMarkedKVMass n) (actualPalmMarkedKVMassPositive n) (actualPalmTaggedDriftCloud ρ p k):=by
      simp [a,actualPalmPhysicalResolventGraphAllMass,actualPalmMarkedKVMassPositive]
    change ‖(q n).1-(a n).1‖<_
    rw [←dist_eq_norm,he]
    exact hA n
  have hDzero:Tendsto (fun n=>q n-a n) atTop (𝓝 0):=by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hM:Tendsto (fun n=>(actualPalmMarkedKVMass n)^2) atTop (𝓝 0):=by
      simpa using ((actualPalmMarkedKVMassLimit.mono_right nhdsWithin_le_nhds).pow 2)
    filter_upwards [hM.eventually (eventually_lt_nhds hε)] with n hn
    rw [dist_zero_right]
    exact (hD n).trans hn
  have hE:Tendsto (fun n=>G (q n-a n)) atTop (𝓝 0):=by simpa [Function.comp_def] using G.continuous.continuousAt.tendsto.comp hDzero
  have hU:Tendsto (fun n=>G (a n)) atTop (𝓝 u):=hu.comp actualPalmMarkedKVMassLimit
  refine ⟨u,?_⟩
  have H:=hE.add hU
  simp only [zero_add] at H
  apply H.congr'
  filter_upwards [] with n
  rw [map_sub]
  abel

theorem actualPalmMarkedCylinderArrowLimitEnergyCauchy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (u:ActualPalmArrowL2)
    (hU:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u)):
    ∀ε:ℝ,0<ε→∃N:ℕ,∀m≥N,∀n≥N,actualPalmGraphEnergy
      ((actualPalmCylinderLp (V m) (g m) (hg m),actualPalmCylinderGeneratorLp ρ p (V m) (g m) (hg m))-
       (actualPalmCylinderLp (V n) (g n) (hg n),actualPalmCylinderGeneratorLp ρ p (V n) (g n) (hg n)))<ε:=by
  intro ε hε
  let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
  let q:=fun n=>actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n)
  have H:CauchySeq (fun n=>G (q n)):=hU.cauchySeq
  obtain ⟨N,HN⟩:=Metric.cauchySeq_iff.mp H (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨N,fun m hm n hn=>?_⟩
  have He:‖G (q m-q n)‖^2=2*actualPalmGraphEnergy ((q m-q n).1):=
    actualPalmArrowGradientClosedGraphExact ρ hρ hρ1 p hp hpos (q m-q n).1 (q m-q n).2
  have HN':‖G (q m-q n)‖<Real.sqrt ε:=by rw [map_sub,←dist_eq_norm];exact HN m hm n hn
  have hs:‖G (q m-q n)‖^2<ε:=by
    rw [←Real.sq_sqrt hε.le]
    exact (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr HN'
  change actualPalmGraphEnergy ((q m-q n).1)<ε
  linarith

#print axioms actualPalmTaggedKVRealCylinderArrowLimit
#print axioms actualPalmMarkedCylinderArrowLimitEnergyCauchy
end
end ASEPTwoPin
