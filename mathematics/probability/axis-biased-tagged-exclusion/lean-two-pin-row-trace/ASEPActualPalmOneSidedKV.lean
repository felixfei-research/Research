import ASEPActualPalmAllSequenceKV
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmPhysicalResolventGraphAllMass (ρ:ℝ)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (source:GlobalCloudL2) (lam:ℝ):
    (actualPalmCylinderGraph ρ p).topologicalClosure:=
  if h:0<lam then ⟨actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos lam h source,
    (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos lam h source).1⟩ else 0

theorem actualPalmFullResolventKVOneSided (ρ:ℝ)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (B:ℝ) (hB:0≤B) (source:GlobalCloudL2)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g)):
    ∃u:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos,
      let f:=actualPalmPhysicalResolventGraphAllMass ρ hρ hρ1 p hp hpos source
      let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
      Tendsto (fun lam=>lam*‖(f lam).1.1‖^2) (nhdsWithin 0 (Ioi 0)) (𝓝 0)∧
      Tendsto (fun lam=>G (f lam)) (nhdsWithin 0 (Ioi 0)) (𝓝 u.1):=by
  obtain ⟨u,H⟩:=actualPalmFullResolventKVAllSequences ρ hρ hρ1 p hp hpos hx hy B hB source hDual
  refine ⟨u,?_⟩
  intro f G
  have hSeq:∀(s:ℕ→ℝ),Tendsto s atTop (nhdsWithin 0 (Ioi 0))→
    Tendsto (fun n=>s n*‖(f (s n)).1.1‖^2) atTop (𝓝 0)∧Tendsto (fun n=>G (f (s n))) atTop (𝓝 u.1):=by
    intro s hs
    have hpos':∀ᶠ n in atTop,0<s n:=hs self_mem_nhdsWithin
    let l:=fun n=>if 0<s n then s n else 1
    have hL:∀n,0<l n:=by intro n;unfold l;split_ifs <;> positivity
    have hl:Tendsto l atTop (𝓝 0):=by
      apply (hs.mono_right nhdsWithin_le_nhds).congr'
      filter_upwards [hpos'] with n hn
      simp [l,hn]
    have H':=H l hL hl
    constructor
    · apply H'.1.congr'
      filter_upwards [hpos'] with n hn
      simp [f,actualPalmPhysicalResolventGraphAllMass,l,hn]
    · apply H'.2.congr'
      filter_upwards [hpos'] with n hn
      simp [f,G,actualPalmPhysicalResolventGraphAllMass,l,hn];rfl
  exact ⟨tendsto_iff_seq_tendsto.mpr fun s hs=>(hSeq s hs).1,tendsto_iff_seq_tendsto.mpr fun s hs=>(hSeq s hs).2⟩

theorem actualPalmTaggedResidualFixedSourceKV (ρ:ℝ)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    ∃u:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos,
      let f:=actualPalmPhysicalResolventGraphAllMass ρ hρ hρ1 p hp hpos (actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv)
      let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
      Tendsto (fun lam=>lam*‖(f lam).1.1‖^2) (nhdsWithin 0 (Ioi 0)) (𝓝 0)∧
      Tendsto (fun lam=>G (f lam)) (nhdsWithin 0 (Ioi 0)) (𝓝 u.1):=by
  obtain ⟨C,hC,h⟩:=actualPalmResidualLimitTrueAbsolute ρ hρ hρ1 p hp hpos hx hy k hv
  apply actualPalmFullResolventKVOneSided ρ hρ hρ1 p hp hpos hx hy C hC.le
  intro a ha
  have hE:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos a ha
  have H:=actualPalmGraphUnitDualSquared ρ p _ C hC h a ha hE
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hE]
  exact H
#print axioms actualPalmFullResolventKVOneSided
#print axioms actualPalmTaggedResidualFixedSourceKV
end
end ASEPTwoPin
