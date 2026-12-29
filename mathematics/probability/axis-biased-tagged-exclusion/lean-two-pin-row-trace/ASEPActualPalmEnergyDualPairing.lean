import ASEPActualPalmEnergyBoundedFactor
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmEnergyDualRiesz (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (B:ℝ) (hB:0≤B) (source:GlobalCloudL2)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g)):
    ∃ v∈actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos,
      ∀g:GlobalCloudL2×GlobalCloudL2,∀hg:g∈(actualPalmCylinderGraph ρ p).topologicalClosure,
        inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos g hg)=inner ℂ source g.1:=by
  let K:=(actualPalmCylinderGraph ρ p).topologicalClosure
  let G:=actualPalmArrowGradientLinear ρ hρ hρ1 p hp hpos
  let T:K→ₗ[ℂ] ℂ:=
    {toFun:=fun a=>inner ℂ source a.1.1
     map_add':=by intro a b;exact inner_add_right _ _ _
     map_smul':=by intro c a;exact inner_smul_right _ _ _}
  have H:∀a:K,‖T a‖≤B*‖G a‖:=by
    intro a
    change ‖inner ℂ source a.1.1‖≤B*‖actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a.1 a.2‖
    rw [norm_inner_symm]
    apply (hDual a.1 a.2).trans
    apply mul_le_mul_of_nonneg_left _ hB
    have h:=actualPalmArrowGradientClosedGraphExact ρ hρ hρ1 p hp hpos a.1 a.2
    have hE:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos a.1 a.2
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
    rw [Real.sq_sqrt hE,h]
    linarith
  obtain ⟨v,hv,h⟩:=actualLinearMapEnergyDualRiesz G T B hB H
  exact ⟨v,hv,fun g hg=>h ⟨g,hg⟩⟩

theorem actualPalmEnergyDualWeakPairing (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (B:ℝ) (hB:0≤B) (source:GlobalCloudL2)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g))
    (F:ℕ→GlobalCloudL2×GlobalCloudL2) (hF:∀n,F n∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (u:ActualPalmArrowL2)
    (hlim:∀v:ActualPalmArrowL2,Tendsto (fun n=>inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos (F n) (hF n))) atTop (𝓝 (inner ℂ v u))):
    ∃ v∈actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos,
      (∀g:GlobalCloudL2×GlobalCloudL2,∀hg:g∈(actualPalmCylinderGraph ρ p).topologicalClosure,
        inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos g hg)=inner ℂ source g.1)∧
      Tendsto (fun n=>inner ℂ source (F n).1) atTop (𝓝 (inner ℂ v u)):=by
  obtain ⟨v,hv,he⟩:=actualPalmEnergyDualRiesz ρ hρ hρ1 p hp hpos B hB source hDual
  exact ⟨v,hv,he,(hlim v).congr' (Eventually.of_forall (fun n=>he (F n) (hF n)))⟩

#print axioms actualPalmEnergyDualRiesz
#print axioms actualPalmEnergyDualWeakPairing
end
end ASEPTwoPin
