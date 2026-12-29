import ASEPActualPalmCylinderOutputEnergyDual
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmZeroMassCylinderWeakEquation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (lam:ℕ→ℝ) (hlam:∀n,0<lam n) (hLamLim:Tendsto lam atTop (𝓝 0))
    (B:ℝ) (hB:0≤B) (source:GlobalCloudL2)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g))
    (u:ActualPalmArrowL2)
    (hlim:∀v:ActualPalmArrowL2,Tendsto (fun n=>inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos
      (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam n) (hlam n) source)
      (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam n) (hlam n) source).1)) atTop (𝓝 (inner ℂ v u)))
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀A,¬A⊆V→g A=0):
    ∃ v∈actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos,
      (∀a:GlobalCloudL2×GlobalCloudL2,∀ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure,
        inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha)=
        inner ℂ (actualPalmCylinderGeneratorLp ρ (actualPalmReflectRate p) V g hG) a.1)∧
      inner ℂ (actualPalmCylinderLp V g hG) source= -inner ℂ v u:=by
  let test:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hG,actualPalmCylinderGeneratorLp ρ (actualPalmReflectRate p) V g hG)
  have htest:test∈(actualPalmCylinderGraph ρ (actualPalmReflectRate p)).topologicalClosure:=
    (actualPalmCylinderGraph ρ (actualPalmReflectRate p)).le_topologicalClosure (Submodule.subset_span ⟨V,g,hG,rfl⟩)
  obtain ⟨C,hC,h⟩:=actualPalmReflectedCylinderOutputEnergyDual ρ hρ hρ1 p hp hpos hx hy V g hG
  exact actualPalmZeroMassWeakEquation ρ hρ hρ1 p hp hpos lam hlam hLamLim B hB source hDual u hlim test htest C hC h

#print axioms actualPalmZeroMassCylinderWeakEquation
end
end ASEPTwoPin
