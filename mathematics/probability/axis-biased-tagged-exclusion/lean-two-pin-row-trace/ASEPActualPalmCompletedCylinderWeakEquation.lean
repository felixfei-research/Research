import ASEPActualPalmShiftCylinderDenseTest
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3500000

theorem actualPalmCompletedCylinderWeakEquation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (lam:ℕ→ℝ) (hlam:∀n,0<lam n) (hLamLim:Tendsto lam atTop (𝓝 0))
    (B:ℝ) (hB:0≤B) (source:GlobalCloudL2)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g))
    (u:ActualPalmArrowL2)
    (hlim:∀v:ActualPalmArrowL2,Tendsto (fun n=>inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos
      (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam n) (hlam n) source)
      (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam n) (hlam n) source).1)) atTop (𝓝 (inner ℂ v u)))
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (hf:Tendsto (fun j=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (f j)) atTop (𝓝 u))
    (V:Finset Site) (g:GlobalCloudL2) (hG:∀A,¬A⊆V→g A=0):
    Tendsto (fun j=>inner ℂ g (f j).1.2) atTop (𝓝 (-inner ℂ g source)):=by
  obtain ⟨v,hv,he,hEq⟩:=actualPalmZeroMassCylinderWeakEquation ρ hρ hρ1 p hp hpos hx hy lam hlam hLamLim B hB source hDual u hlim V g hG
  let test:GlobalCloudL2×GlobalCloudL2:=(g,actualPalmCylinderGeneratorLp ρ (actualPalmReflectRate p) V g hG)
  have htest:test∈(actualPalmCylinderGraph ρ (actualPalmReflectRate p)).topologicalClosure:=
    (actualPalmCylinderGraph ρ (actualPalmReflectRate p)).le_topologicalClosure (Submodule.subset_span ⟨V,g,hG,rfl⟩)
  have H (j:ℕ):inner ℂ g (f j).1.2=inner ℂ v (actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (f j)):=by
    rw [actualPalmClosedCylinderGraphAdjointPair ρ p test (f j).1 htest (f j).2]
    exact (he (f j).1 (f j).2).symm
  have hE: -inner ℂ g source=inner ℂ v u:=by
    change inner ℂ g source= -inner ℂ v u at hEq
    rw [hEq,neg_neg]
  rw [hE]
  exact ((continuous_const.inner continuous_id).tendsto u).comp hf |>.congr (fun j=>(H j).symm)

theorem actualPalmCompletedShiftWeakEquation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (lam:ℕ→ℝ) (hlam:∀n,0<lam n) (hLamLim:Tendsto lam atTop (𝓝 0))
    (B:ℝ) (hB:0≤B) (source:GlobalCloudL2)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g))
    (u:ActualPalmArrowL2)
    (hlim:∀v:ActualPalmArrowL2,Tendsto (fun n=>inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos
      (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam n) (hlam n) source)
      (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam n) (hlam n) source).1)) atTop (𝓝 (inner ℂ v u)))
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (hf:Tendsto (fun j=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (f j)) atTop (𝓝 u))
    (n:ℕ) (g:GlobalCloudL2) (hG:∀A,A.card≠n→g A=0)
    (hUni:ActualPalmUniformTestBound n (fun j g=>inner ℂ (actualPalmTotalShiftLaplacian g) (f j).1.2)):
    Tendsto (fun j=>inner ℂ (actualPalmTotalShiftLaplacian g) (f j).1.2) atTop
      (𝓝 (-inner ℂ (actualPalmTotalShiftLaplacian g) source)):=by
  apply actualPalmWeakCylinderToShiftTest n (fun j=>(f j).1.2) source _ hUni g hG
  intro V g hG
  exact actualPalmCompletedCylinderWeakEquation ρ hρ hρ1 p hp hpos hx hy lam hlam hLamLim B hB source hDual u hlim f hf V g hG

#print axioms actualPalmCompletedCylinderWeakEquation
#print axioms actualPalmCompletedShiftWeakEquation
end
end ASEPTwoPin
