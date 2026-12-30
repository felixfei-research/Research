import ASEP1DCylinderHitMeasure
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def lineVacancySet (B:Finset ℤ):Set ActualPalmConfig:={η|∀x∈B,lineConfig η x=false}
theorem lineVacancySet_support (B:Finset ℤ):
    ∀η ξ:ActualPalmConfig,(∀x∈B.map lineEmbedding,η x=ξ x)→(η∈lineVacancySet B↔ξ∈lineVacancySet B):=by
  intro η ξ h
  have he:∀x∈B,lineConfig η x=lineConfig ξ x:=fun x hx=>h _ (Finset.mem_map.mpr ⟨x,hx,rfl⟩)
  change (∀x∈B,lineConfig η x=false)↔∀x∈B,lineConfig ξ x=false
  constructor
  · intro H x hx;rw [←he x hx,H x hx]
  · intro H x hx;rw [he x hx,H x hx]
theorem lineVacancySet_mass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (B:Finset ℤ):
    actualPalmBernoulliMeasure ρ hρ hρ1 (lineVacancySet B)=ENNReal.ofReal ((1-ρ)^B.card):=by
  let A:Set (ℤ→Bool):={η|∀x∈B,η x=false}
  have hAm:MeasurableSet A:=by
    rw [show A=⋂x:ℤ,⋂(_ : x∈B),(fun η:ℤ→Bool=>η x) ⁻¹' {false} from by ext η;simp [A]]
    exact MeasurableSet.iInter fun x=>MeasurableSet.iInter fun _=>(measurableSet_singleton _).preimage (measurable_pi_apply x)
  change actualPalmBernoulliMeasure ρ hρ hρ1 (lineConfig ⁻¹' A)=_
  rw [←Measure.map_apply lineConfig_measurable hAm]
  exact finiteVacancyMass ρ hρ hρ1 B
theorem actualNoVacancyBlocksAllTime (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (B:ℕ→Finset ℤ) (hB:∀n,(B n).card=n) (T:NNReal) (hT:0<T):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,t≤T→∃n x,x∈B n∧envAt S a t x=true:=by
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let E:=fun n=>eventualGridHit (fun m=>cylinderGridHit (fun i=>envCylinderEvent D (lineVacancySet (B n)) (rankMeshTime 0 (rankMeshWidth 0 T m) i)) (m+1))
  have hE:∀n,μ (E n)≤ENNReal.ofReal ((1-ρ)^n*(1+(T:ℝ)*((2*(n:ℝ)+1)*(∑z∈D,q z)))):=by
    intro n
    have H:=envCylinderEventualGridHit_mass ρ hρ hρ1 D ((B n).map lineEmbedding) (embeddedSupport_nonzero S hS) q (embeddedRate_nonneg p hp) (lineVacancySet (B n)) (lineVacancySet_support (B n)) T hT
    rw [lineVacancySet_mass ρ hρ hρ1,Finset.card_map,hB n] at H
    have h0:0≤(T:ℝ)*((2*(n:ℝ)+1)*(∑z∈D,q z)):=mul_nonneg T.2 (mul_nonneg (by positivity) (Finset.sum_nonneg fun z _=>embeddedRate_nonneg p hp z))
    rw [←ENNReal.ofReal_one,←ENNReal.ofReal_add (by norm_num:0≤(1:ℝ)) h0,←ENNReal.ofReal_mul (pow_nonneg (by linarith:0≤1-ρ) _)] at H
    exact H
  have hlim:Tendsto (fun n:ℕ=>ENNReal.ofReal ((1-ρ)^n*(1+(T:ℝ)*((2*(n:ℝ)+1)*(∑z∈D,q z))))) atTop (𝓝 0):=by
    have H1:Tendsto (fun n:ℕ=>(1-ρ)^n) atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith:0≤1-ρ) (by linarith:1-ρ<1)
    have H2:Tendsto (fun n:ℕ=>(n:ℝ)*(1-ρ)^n) atTop (𝓝 0):=tendsto_self_mul_const_pow_of_lt_one (by linarith:0≤1-ρ) (by linarith:1-ρ<1)
    let c:ℝ:=(T:ℝ)*(∑z∈D,q z)
    have H3:=((tendsto_const_nhds (x:=1+c)).mul H1).add ((tendsto_const_nhds (x:=2*c)).mul H2)
    have H4:Tendsto (fun n:ℕ=>(1-ρ)^n*(1+(T:ℝ)*((2*(n:ℝ)+1)*(∑z∈D,q z)))) atTop (𝓝 0):=by
      apply (show Tendsto _ atTop (𝓝 (0:ℝ)) from by simpa only [mul_zero,add_zero] using H3).congr
      intro n;unfold c;ring
    simpa using ENNReal.tendsto_ofReal H4
  have hnull:μ (⋂n:ℕ,E n)=0:=by
    apply le_antisymm _ bot_le
    apply ge_of_tendsto hlim
    apply Eventually.of_forall;intro n
    exact (measure_mono (iInter_subset E n)).trans (hE n)
  have hnot:∀ᵐa∂μ,a∉⋂n:ℕ,E n:=by
    rw [ae_iff];convert hnull using 1;congr 1;ext a;simp
  have hpath:∀ᵐa∂μ,∀n:ℕ,(∃s≤T,asepFiniteRangeMarkedEnvRegularization D a s∈lineVacancySet (B n))→a∈E n:=by
    rw [ae_all_iff];intro n
    exact envCylinderGridHit_ae_eventually ρ hρ hρ1 D ((B n).map lineEmbedding) q (embeddedRate_nonneg p hp) (lineVacancySet (B n)) (lineVacancySet_support (B n)) T hT
  filter_upwards [hnot,hpath] with a ha hb
  intro t ht
  by_contra H
  apply ha
  simp only [mem_iInter];intro n
  apply hb n
  refine ⟨t,ht,?_⟩
  intro x hx
  cases he:envAt S a t x
  · exact he
  · exact False.elim (H ⟨n,x,hx,he⟩)
theorem actualEnvInfiniteAllTime (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,
      (∀k:ℤ,∃x≥k,envAt S a t x=true)∧(∀k:ℤ,∃x≤k,envAt S a t x=true):=by
  have hR:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀m:ℕ,∀k:ℤ,∀t:NNReal,t≤(m+1:NNReal)→∃n x,x∈rightBlock k n∧envAt S a t x=true:=by
    rw [ae_all_iff];intro m;rw [ae_all_iff];intro k
    exact actualNoVacancyBlocksAllTime S hS ρ hρ hρ1 p hp (rightBlock k) (fun n=>by simp [rightBlock]) _ (by positivity)
  have hL:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀m:ℕ,∀k:ℤ,∀t:NNReal,t≤(m+1:NNReal)→∃n x,x∈leftBlock k n∧envAt S a t x=true:=by
    rw [ae_all_iff];intro m;rw [ae_all_iff];intro k
    exact actualNoVacancyBlocksAllTime S hS ρ hρ hρ1 p hp (leftBlock k) (fun n=>by simp [leftBlock]) _ (by positivity)
  filter_upwards [hR,hL] with a hr hl
  intro t
  obtain ⟨m,hm⟩:=exists_nat_gt t
  have hT:t≤(m+1:NNReal):=hm.le.trans (le_add_of_nonneg_right (by positivity))
  constructor
  · intro k
    obtain ⟨n,x,hx,he⟩:=hr m k t hT
    obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hx
    exact ⟨_,by change k≤k+(j:ℤ);omega,he⟩
  · intro k
    obtain ⟨n,x,hx,he⟩:=hl m k t hT
    obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hx
    exact ⟨_,by change k-(j:ℤ)≤k;omega,he⟩
#print axioms lineVacancySet_support
#print axioms lineVacancySet_mass
#print axioms actualNoVacancyBlocksAllTime
#print axioms actualEnvInfiniteAllTime
end
end ASEP1D
