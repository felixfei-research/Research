import ASEPActualPalmEnergyGappedWeakExtraction
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmFullResolventLambdaPairZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℕ→ℝ) (hlam:∀n,0<lam n)
    (hlim:Tendsto lam atTop (𝓝 0)) (B:ℝ) (hB:0≤B) (source:GlobalCloudL2)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g)) (h:GlobalCloudL2):
    Tendsto (fun n=>(lam n:ℂ)*inner ℂ h (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam n) (hlam n) source).1) atTop (𝓝 0):=by
  let f:=fun n=>actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam n) (hlam n) source
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hupper:Tendsto (fun n=>‖h‖*B*Real.sqrt (lam n)) atTop (𝓝 0):=by
    simpa using tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hlim)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _=>norm_nonneg _)
  intro n
  have he:=actualPalmFullResolventTrueEnergyBound ρ hρ hρ1 p hp hpos (lam n) B (hlam n) hB source hDual
  have hf:=(actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam n) (hlam n) source).1
  have hE:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos (f n) hf
  have hMass:lam n*‖(f n).1‖^2≤B^2:=by change lam n*‖(f n).1‖^2+actualPalmGraphEnergy (f n)≤B^2 at he;linarith
  have hM:Real.sqrt (lam n)*‖(f n).1‖≤B:=by
    apply (sq_le_sq₀ (by positivity) hB).mp
    rw [mul_pow,Real.sq_sqrt (hlam n).le];exact hMass
  change ‖(lam n:ℂ)*inner ℂ h (f n).1‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hlam n)]
  calc
    _≤lam n*(‖h‖*‖(f n).1‖):=mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (hlam n).le
    _=‖h‖*Real.sqrt (lam n)*(Real.sqrt (lam n)*‖(f n).1‖):=by
      have hh:=Real.sq_sqrt (hlam n).le
      nlinarith [congrArg (fun x:ℝ=>x*‖h‖*‖(f n).1‖) hh]
    _≤‖h‖*Real.sqrt (lam n)*B:=mul_le_mul_of_nonneg_left hM (by positivity)
    _=_:=by ring

theorem actualPalmZeroMassWeakEquation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℕ→ℝ) (hlam:∀n,0<lam n)
    (hLamLim:Tendsto lam atTop (𝓝 0)) (B:ℝ) (hB:0≤B) (source:GlobalCloudL2)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g))
    (u:ActualPalmArrowL2)
    (hlim:∀v:ActualPalmArrowL2,Tendsto (fun n=>inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos
      (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam n) (hlam n) source)
      (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam n) (hlam n) source).1)) atTop (𝓝 (inner ℂ v u)))
    (test:GlobalCloudL2×GlobalCloudL2) (htest:test∈(actualPalmCylinderGraph ρ (actualPalmReflectRate p)).topologicalClosure)
    (C:ℝ) (hC:0≤C)
    (hTestDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 test.2‖≤C*Real.sqrt (actualPalmGraphEnergy g)):
    ∃ v∈actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos,
      (∀g:GlobalCloudL2×GlobalCloudL2,∀hg:g∈(actualPalmCylinderGraph ρ p).topologicalClosure,
        inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos g hg)=inner ℂ test.2 g.1)∧
      inner ℂ test.1 source= -inner ℂ v u:=by
  let f:=fun n=>actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam n) (hlam n) source
  let hf:=fun n=>(actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam n) (hlam n) source).1
  obtain ⟨v,hv,hvEq,hvlim⟩:=actualPalmEnergyDualWeakPairing ρ hρ hρ1 p hp hpos C hC test.2 hTestDual f hf u hlim
  refine ⟨v,hv,hvEq,?_⟩
  have hl:=actualPalmFullResolventLambdaPairZero ρ hρ hρ1 p hp hpos lam hlam hLamLim B hB source hDual test.1
  have H:=hl.sub hvlim
  have he:∀n,(lam n:ℂ)*inner ℂ test.1 (f n).1-inner ℂ test.2 (f n).1=inner ℂ test.1 source:=by
    intro n
    have h:=congrArg (fun g:GlobalCloudL2=>inner ℂ test.1 g) (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam n) (hlam n) source).2
    change inner ℂ test.1 ((lam n:ℂ) • (f n).1-(f n).2)=_ at h
    rw [inner_sub_right,inner_smul_right,actualPalmClosedCylinderGraphAdjointPair ρ p test (f n) htest (hf n)] at h
    exact h
  have hconst:Tendsto (fun n=>(lam n:ℂ)*inner ℂ test.1 (f n).1-inner ℂ test.2 (f n).1) atTop (𝓝 (inner ℂ test.1 source)):=
    tendsto_const_nhds.congr' (Eventually.of_forall (fun n=>(he n).symm))
  simpa only [zero_sub] using tendsto_nhds_unique hconst H

#print axioms actualPalmFullResolventLambdaPairZero
#print axioms actualPalmZeroMassWeakEquation
end
end ASEPTwoPin
