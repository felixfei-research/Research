import ASEPActualPalmWeakClustersUnique
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 8000000

theorem actualPalmFullResolventKVAllSequences (ρ:ℝ)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (B:ℝ) (hB:0≤B) (source:GlobalCloudL2)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g)):
    ∃u:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos,
      ∀ (lam:ℕ→ℝ) (hlam:∀i,0<lam i),Tendsto lam atTop (𝓝 0)→
        let f:=fun n=>actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam n) (hlam n) source
        let G:=fun n=>actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos (f n)
          (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam n) (hlam n) source).1
        Tendsto (fun n=>lam n*‖(f n).1‖^2) atTop (𝓝 0) ∧ Tendsto G atTop (𝓝 u.1):=by
  let s:=fun n:ℕ=>((n:ℝ)+1)⁻¹
  have hs:∀n,0<s n:=by intro n;unfold s;positivity
  have hs0:Tendsto s atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨u,hu,φ,hφ,huB,huW⟩:=actualPalmFullResolventTrueEnergyWeakSubsequence ρ hρ hρ1 p hp hpos s hs B hB source hDual
  let U:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos:=⟨u,hu⟩
  refine ⟨U,fun lam hlam hl=>?_⟩
  let f:=fun n=>actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam n) (hlam n) source
  let G:=fun n=>actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos (f n)
        (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam n) (hlam n) source).1
  let M:=fun n=>lam n*‖(f n).1‖^2
  change Tendsto M atTop (𝓝 0)∧Tendsto G atTop (𝓝 u)
  have hSub:(∀ns:ℕ→ℕ,Tendsto ns atTop atTop→∃ ψ:ℕ→ℕ,Tendsto (fun n=>M (ns (ψ n))) atTop (𝓝 0)∧Tendsto (fun n=>G (ns (ψ n))) atTop (𝓝 u)):=by
    intro ns hns
    let l:=lam∘ns
    have hL:∀n,0<l n:=fun n=>hlam (ns n)
    have hl0:Tendsto l atTop (𝓝 0):=hl.comp hns
    obtain ⟨v,hv,ψ,hψ,hvB,hvW⟩:=actualPalmFullResolventTrueEnergyWeakSubsequence ρ hρ hρ1 p hp hpos l hL B hB source hDual
    let V:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos:=⟨v,hv⟩
    have he:U=V:=actualPalmWeakClustersUnique ρ hρ hρ1 p hp hpos hx hy B hB source hDual (s∘φ) (l∘ψ) (fun n=>hs (φ n)) (fun n=>hL (ψ n)) (hs0.comp hφ.tendsto_atTop) (hl0.comp hψ.tendsto_atTop) U V huW hvW
    have H:=actualPalmCanonicalWeakClusterStrong ρ hρ hρ1 p hp hpos hx hy B hB source hDual (l∘ψ) (fun n=>hL (ψ n)) (hl0.comp hψ.tendsto_atTop) V hvW
    rw [←he] at H
    exact ⟨ψ,H⟩
  exact ⟨tendsto_of_subseq_tendsto (fun ns hns=>let ⟨ψ,hM,hG⟩:=hSub ns hns;⟨ψ,hM⟩),tendsto_of_subseq_tendsto (fun ns hns=>let ⟨ψ,hM,hG⟩:=hSub ns hns;⟨ψ,hG⟩)⟩

#print axioms actualPalmFullResolventKVAllSequences
end
end ASEPTwoPin
