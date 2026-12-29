import ASEPActualPalmZeroMassEnergyDefect
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmFullResolventWeakEnergyCriterion (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℕ→ℝ) (hlam:∀n,0<lam n)
    (B:ℝ) (hB:0≤B) (source:GlobalCloudL2)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g))
    (u:ActualPalmArrowL2)
    (hlim:∀v:ActualPalmArrowL2,Tendsto (fun n=>inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos
      (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam n) (hlam n) source)
      (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam n) (hlam n) source).1)) atTop (𝓝 (inner ℂ v u)))
    (henergy:∀v∈actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos,
      (∀g:GlobalCloudL2×GlobalCloudL2,∀hg:g∈(actualPalmCylinderGraph ρ p).topologicalClosure,
        inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos g hg)=inner ℂ source g.1)→
      (inner ℂ v u).re≤‖u‖^2/2):
    let f:=fun n=>actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam n) (hlam n) source
    let G:=fun n=>actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos (f n)
      (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam n) (hlam n) source).1
    Tendsto (fun n=>lam n*‖(f n).1‖^2) atTop (𝓝 0) ∧ Tendsto G atTop (𝓝 u):=by
  intro f G
  obtain ⟨v,hv,he,hn,hl⟩:=actualPalmFullResolventEnergyDefect ρ hρ hρ1 p hp hpos lam hlam B hB source hDual u hlim
  have H:(inner ℂ v u).re-‖u‖^2/2=0:=by linarith [henergy v hv he]
  rw [H] at hl
  have hMass:∀n,0≤lam n*‖(f n).1‖^2:=by intro n;have:=hlam n;positivity
  change Tendsto (fun n=>lam n*‖(f n).1‖^2+‖u-G n‖^2/2) atTop (𝓝 0) at hl
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl hMass (fun n=>le_add_of_nonneg_right (by positivity)),?_⟩
  have hsq:Tendsto (fun n=>‖u-G n‖^2/2) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _=>by positivity) (fun n=>le_add_of_nonneg_left (hMass n))
  have hs:=hsq.const_mul 2
  have hs':Tendsto (fun n=>‖u-G n‖^2) atTop (𝓝 0):=by
    convert hs using 2 <;> ring
  have hh:=Real.continuous_sqrt.continuousAt.tendsto.comp hs'
  have hnorm:Tendsto (fun n=>‖u-G n‖) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact hnorm.congr' (Eventually.of_forall (fun n=>norm_sub_rev _ _))

#print axioms actualPalmFullResolventWeakEnergyCriterion
end
end ASEPTwoPin
