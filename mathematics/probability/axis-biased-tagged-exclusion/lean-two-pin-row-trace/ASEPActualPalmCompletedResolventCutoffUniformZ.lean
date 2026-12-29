import ASEPActualPalmCompletedCutoffWeakZBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmCompletedResolventCutoffUniformZ (T q α ρ c γ B:ℝ)
    (hT:1≤T) (hα:0<α) (hα1:α<1) (hq:4≤q) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hB:0≤B)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (hTC:∀k:ℕ,actualPalmReferenceUpperConstant p*((k+2:ℕ):ℝ≥0∞)≤ENNReal.ofReal (T*((k:ℝ)+2)/4)):
    ∃ Cstar:ℝ,0≤Cstar∧∀ (source:GlobalCloudL2),
      (∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g))→
      ∀ (lam:ℕ→ℝ) (hlam:∀i,0<lam i),Tendsto lam atTop (𝓝 0)→
      ∀ (u:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos),
      (∀v:ActualPalmArrowL2,Tendsto (fun i=>inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos
        (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam i) (hlam i) source)
        (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam i) (hlam i) source).1)) atTop (𝓝 (inner ℂ v u.1)))→
      ∀ (s:ℕ→UnitTorus2→ℝ) (hs:∀n,Measurable (s n)) (hb:∀n z,0≤s n z∧s n z≤1)
      (J:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos→L[ℂ] GlobalCloudL2),
      (∀a ha n hn,actualCloudDegreeLpRestriction (J ⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a ha⟩) n=
      actualFixedCutoffLp n hn (s n) (hs _) (hb _) a.1)→
      ∀ (μ:ℝ) (hμ:0<μ),
      let t:=fun n:ℕ=>T*((n:ℝ)+1)
      let w:=fun n:ℕ=>((n:ℝ)+1)^(-q)
      let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [t];linarith [show 0≤(n:ℝ) by positivity]
      (∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) μ (t (k+1)) (w (k+1)) α ρ 8 hμ (ht (k+1)) (actualPalmTaggedVelocity p) (actualCloudDegreeLpRestriction (J u) (k+1)))≤ENNReal.ofReal Cstar:=by
  obtain ⟨C,hC,hZ⟩:=actualPalmBallisticFullResolventUniformZ T q α ρ c γ B hT hα hα1 hq hc hγ hγ1 hB hρ hρ1 p hp hpos hx hy hTC
  refine ⟨C,hC,?_⟩
  intro source hDual lam hlam hl u hu s hs hb J hJ μ hμ
  let f:=fun i=>actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam i) (hlam i) source
  let hf:=fun i=>(actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam i) (hlam i) source).1
  exact actualPalmCompletedCutoffWeakZBound T q α ρ hT hα.le hρ hρ1 p hp hpos lam hlam hl f hf u hu C hC (fun i=>hZ (lam i) (hlam i) source hDual) s hs hb J hJ μ hμ

#print axioms actualPalmCompletedResolventCutoffUniformZ
end
end ASEPTwoPin
