import ASEPFiniteRangeActualConditionalTaggedKVSeq
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeRateOrdinaryResolventAllMass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:ASEPFiniteRangePositiveRate D) (lam:ℝ) (f:GlobalCloudL2):GlobalCloudL2×asepFiniteRangeRateEnergy ρ hρ hρ1 D hD p:=
  if h:0<lam then
    let a:=asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p.rate p.nonneg p.positive lam h f
    (((Real.sqrt lam:ℂ) • a.1.1),asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD p.rate p.nonneg p.positive a)
  else 0

theorem asepFiniteRangeActualConditionalTaggedKVOneSided (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (hU:asepFiniteRangeUnitSupport⊆D)
    (hSym:∀z,-z∈D↔z∈D) (p:ASEPFiniteRangePositiveRate D)
    (M:ℝ) (hM:∀k,|asepFiniteRangeRateMean D p.rate k|/2<M) (K C:ℝ) (hK:1≤K) (hC:0≤C)
    (hform:let c:=asepFiniteRangeMatchedRateData D hU p.rate M hM
      ∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f∧
      asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f)
    (hsector:let c:=asepFiniteRangeMatchedRateData D hU p.rate M hM
      let d:=asepFiniteRangeMatchedDifference D hU p.rate M hM
      let r:=asepFiniteRangeCushionRateData D hU d
      let t:=asepFiniteRangeCushionedRateData D hU d (asepFiniteRangeMatchedDifferenceOutsideNonneg D hU p.rate p.nonneg M hM)
      ∀u v:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD t-asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r) u) v.1‖≤
        C*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c u‖*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c v‖)
    (hv:∃i,asepFiniteRangeRateMean D p.rate i≠0) (k:Fin 2)
    :
    ∃u:asepFiniteRangeRateEnergy ρ hρ hρ1 D hD p,
      Tendsto (fun lam=>asepFiniteRangeRateOrdinaryResolventAllMass ρ hρ hρ1 D hD p lam
        (asepFiniteRangeDriftCloud ρ D p.rate k)) (nhdsWithin 0 (Ioi 0)) (𝓝 (0,u)):=by
  let E:=asepFiniteRangeRateEnergy ρ hρ hρ1 D hD p
  let A:=fun lam=>asepFiniteRangeRateOrdinaryResolventAllMass ρ hρ hρ1 D hD p lam (asepFiniteRangeDriftCloud ρ D p.rate k)
  have H(s:ℕ→ℝ)(hs:∀n,0<s n)(hs0:Tendsto s atTop (𝓝 0)):∃u:E,Tendsto (fun n=>A (s n)) atTop (𝓝 (0,u)):=by
    obtain ⟨u,hu⟩:=asepFiniteRangeActualConditionalTaggedKVSeq ρ hρ hρ1 D hD hU hSym p M hM K C hK hC hform hsector hv k s hs hs0
    exact ⟨u,hu.congr' (Eventually.of_forall fun n=>by simp [A,asepFiniteRangeRateOrdinaryResolventAllMass,hs n])⟩
  obtain ⟨z,hz⟩:=asepPositiveSequenceLimitUnique A (fun s hs hs0=>by obtain ⟨u,hu⟩:=H s hs hs0;exact ⟨(0,u),hu⟩)
  let r(n:ℕ):ℝ:=((n:ℝ)+1)⁻¹
  have hr:∀n,0<r n:=by intro n;unfold r;positivity
  have hr0:Tendsto r atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨u,hu⟩:=H r hr hr0
  have he:z=(0,u):=tendsto_nhds_unique (hz r hr hr0) hu
  refine ⟨u,?_⟩
  rw [←he]
  apply tendsto_iff_seq_tendsto.mpr
  intro s hs
  have hpos':∀ᶠ n in atTop,0<s n:=hs self_mem_nhdsWithin
  let r':=fun n=>if 0<s n then s n else 1
  have hR:∀n,0<r' n:=by intro n;unfold r';split_ifs <;> positivity
  have hr'0:Tendsto r' atTop (𝓝 0):=by
    apply (hs.mono_right nhdsWithin_le_nhds).congr'
    filter_upwards [hpos'] with n hn
    simp [r',hn]
  apply (hz r' hR hr'0).congr'
  filter_upwards [hpos'] with n hn
  simp [r',hn,A]

#print axioms asepFiniteRangeRateOrdinaryResolventAllMass
#print axioms asepFiniteRangeActualConditionalTaggedKVOneSided
end
end ASEPTwoPin
