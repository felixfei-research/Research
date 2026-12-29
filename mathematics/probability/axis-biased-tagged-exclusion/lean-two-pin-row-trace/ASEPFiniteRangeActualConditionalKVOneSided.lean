import ASEPFiniteRangeActualAllSequenceZeroMass
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeRateDualResolventAllMass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (p:ASEPFiniteRangePositiveRate D) (lam:ℝ):
    asepFiniteRangeRateEnergy ρ hρ hρ1 D hD p→L[ℂ] (GlobalCloudL2×asepFiniteRangeRateEnergy ρ hρ hρ1 D hD p):=
  if h:0<lam then asepFiniteRangeRateDualResolvent ρ hρ hρ1 D hD hD' p lam h else 0

theorem asepFiniteRangeActualKVAllSequenceOperator (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (p:ASEPFiniteRangePositiveRate D)
    (H:∀(lam:ℕ→ℝ)(hlam:∀n,0<lam n),Tendsto lam atTop (𝓝 0)→
      ASEPFiniteRangeActualKVSeqData ρ hρ hρ1 D hD hD' p lam hlam):
    let E:=asepFiniteRangeRateEnergy ρ hρ hρ1 D hD p
    ∃A₀:E→L[ℂ] (GlobalCloudL2×E),‖A₀‖≤2∧(∀b,(A₀ b).1=0)∧
      ∀b,Tendsto (fun lam=>asepFiniteRangeRateDualResolventAllMass ρ hρ hρ1 D hD hD' p lam b) (nhdsWithin 0 (Ioi 0)) (𝓝 (A₀ b)):=by
  intro E
  let A:=asepFiniteRangeRateDualResolventAllMass ρ hρ hρ1 D hD hD' p
  let l:=nhdsWithin (0:ℝ) (Ioi 0)
  have hs:∀b:E,∃u:E,Tendsto (fun lam=>A lam b) l (𝓝 (0,u)):=by
    intro b
    have H'(s:ℕ→ℝ)(hs:∀n,0<s n)(hs0:Tendsto s atTop (𝓝 0)):∃u:GlobalCloudL2×E,Tendsto (fun n=>A (s n) b) atTop (𝓝 u):=by
      obtain ⟨L,hL,hM,hlim⟩:=H s hs hs0
      exact ⟨L b,(hlim b).congr' (Eventually.of_forall fun n=>by simp [A,asepFiniteRangeRateDualResolventAllMass,hs n])⟩
    obtain ⟨z,hz⟩:=asepPositiveSequenceLimitUnique (fun lam=>A lam b) H'
    let r(n:ℕ):ℝ:=((n:ℝ)+1)⁻¹
    have hr:∀n,0<r n:=by intro n;unfold r;positivity
    have hr0:Tendsto r atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    obtain ⟨L,hL,hM,hlim⟩:=H r hr hr0
    have he:z=L b:=tendsto_nhds_unique (hz r hr hr0) ((hlim b).congr' (Eventually.of_forall fun n=>by simp [A,asepFiniteRangeRateDualResolventAllMass,hr n]))
    refine ⟨z.2,?_⟩
    have hz0:z.1=0:=by rw [he,hM]
    rw [←show z=(0,z.2) from Prod.ext hz0 rfl]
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
    simp [r',hn]
  choose u hu using hs
  have hbound:∀ᶠlam in l,‖A lam‖≤2:=by
    filter_upwards [show ∀ᶠlam:ℝ in l,0<lam from self_mem_nhdsWithin] with lam hlam
    unfold A asepFiniteRangeRateDualResolventAllMass
    rw [dif_pos hlam]
    exact asepFiniteRangeActualFullEnergyDualResolventBound ρ hρ hρ1 D hD p.rate p.nonneg p.positive hD' p.reflectedPositive lam hlam
  obtain ⟨A₀,hA₀,hop⟩:=asepStrongOperatorLimitCLM l A 2 (by norm_num) hbound (fun b=>(0,u b)) hu
  exact ⟨A₀,hop,fun b=>by rw [hA₀],fun b=>by rw [hA₀];exact hu b⟩

#print axioms asepFiniteRangeActualKVAllSequenceOperator
end
end ASEPTwoPin
