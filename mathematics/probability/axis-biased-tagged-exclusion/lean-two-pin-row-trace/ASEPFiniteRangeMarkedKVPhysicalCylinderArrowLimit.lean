import ASEPFiniteRangeMarkedKVPhysicalCylinderSelection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
def asepFiniteRangeArrowGradientCLM (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i):
    (asepFiniteRangeCylinderGraph ρ D p).topologicalClosure→L[ℂ] ASEPFiniteRangeArrowL2 D:=
  (asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos).mkContinuous (Real.sqrt 2) (by
    intro a
    have h:=asepFiniteRangeArrowGradientGraphEnergyUpper ρ hρ hρ1 D hD p hp hpos a.1 a.2
    have h':actualPalmGraphEnergy a.1≤‖a‖^2:=actualPalmGraphEnergyNormUpper _
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
    exact h.trans (mul_le_mul_of_nonneg_left h' (by norm_num)))
def asepFiniteRangeMarkedCylinderGraphVector (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    (asepFiniteRangeCylinderGraph ρ D p).topologicalClosure:=
  ⟨(actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D p V g hg),
   (asepFiniteRangeCylinderGraph ρ D p).le_topologicalClosure (Submodule.subset_span ⟨V,g,hg,rfl⟩)⟩

theorem asepFiniteRangeMarkedCylinderArrowLimitEnergyCauchy (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (u:(ASEPFiniteRangeArrowL2 D))
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u)):
    ∀ε:ℝ,0<ε→∃N:ℕ,∀m≥N,∀n≥N,actualPalmGraphEnergy
      ((actualPalmCylinderLp (V m) (g m) (hg m),asepFiniteRangeCylinderGeneratorLp ρ D p (V m) (g m) (hg m))-
       (actualPalmCylinderLp (V n) (g n) (hg n),asepFiniteRangeCylinderGeneratorLp ρ D p (V n) (g n) (hg n)))<ε:=by
  intro ε hε
  let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos
  let q:=fun n=>asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n)
  have H:CauchySeq (fun n=>G (q n)):=hU.cauchySeq
  obtain ⟨N,HN⟩:=Metric.cauchySeq_iff.mp H (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨N,fun m hm n hn=>?_⟩
  have He:‖G (q m-q n)‖^2=2*actualPalmGraphEnergy ((q m-q n).1):=
    asepFiniteRangeArrowGradientClosedGraphExact ρ hρ hρ1 D hD p hp hpos (q m-q n).1 (q m-q n).2
  have HN':‖G (q m-q n)‖<Real.sqrt ε:=by rw [map_sub,←dist_eq_norm];exact HN m hm n hn
  have hs:‖G (q m-q n)‖^2<ε:=by
    rw [←Real.sq_sqrt hε.le]
    exact (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr HN'
  change actualPalmGraphEnergy ((q m-q n).1)<ε
  linarith

theorem asepFiniteRangeTaggedKVRealCylinderArrowLimit (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hA:∀n,dist (actualPalmCylinderLp (V n) (g n) (hg n),asepFiniteRangeCylinderGeneratorLp ρ D p (V n) (g n) (hg n))
      (asepFiniteRangePhysicalResolventPair D hD ρ hρ hρ1 p hp hpos (actualPalmMarkedKVMass n) (actualPalmMarkedKVMassPositive n) (asepFiniteRangeDriftCloud ρ D p k))<
      (actualPalmMarkedKVMass n)^2) (u:ASEPFiniteRangeArrowL2 D)
    (hu:Tendsto (fun n=>asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos
      (asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p hp hpos (actualPalmMarkedKVMass n) (actualPalmMarkedKVMassPositive n) (asepFiniteRangeDriftCloud ρ D p k))) atTop (𝓝 u)):
    Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos
      (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u):=by
  let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos
  let a:=fun n=>asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p hp hpos (actualPalmMarkedKVMass n) (actualPalmMarkedKVMassPositive n) (asepFiniteRangeDriftCloud ρ D p k)
  let q:=fun n=>asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n)
  have hdist:∀n,‖q n-a n‖<(actualPalmMarkedKVMass n)^2:=by
    intro n
    change ‖(q n).1-(a n).1‖<_
    rw [←dist_eq_norm]
    exact hA n
  have hz:Tendsto (fun n=>q n-a n) atTop (𝓝 0):=by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hM:Tendsto (fun n=>(actualPalmMarkedKVMass n)^2) atTop (𝓝 0):=by
      simpa using ((actualPalmMarkedKVMassLimit.mono_right nhdsWithin_le_nhds).pow 2)
    filter_upwards [hM.eventually (eventually_lt_nhds hε)] with n hn
    rw [dist_zero_right]
    exact (hdist n).trans hn
  have hE:Tendsto (fun n=>G (q n-a n)) atTop (𝓝 0):=by simpa [Function.comp_def] using G.continuous.continuousAt.tendsto.comp hz
  have hU:Tendsto (fun n=>G (a n)) atTop (𝓝 u):=hu
  have H:=hE.add hU
  simp only [zero_add] at H
  apply H.congr'
  filter_upwards [] with n
  rw [map_sub]
  abel
#print axioms asepFiniteRangeArrowGradientCLM
#print axioms asepFiniteRangeMarkedCylinderArrowLimitEnergyCauchy
#print axioms asepFiniteRangeTaggedKVRealCylinderArrowLimit
end
end ASEPTwoPin
