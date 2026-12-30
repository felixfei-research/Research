import ASEP1DPhysicalRankHeightFunctional
import ASEP1DHeightHorizonCover
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem physicalRankHeightFunctional_allReal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K) (hm:(∑z∈S,p z*(z:ℝ))≠0) (ε:ℝ) (he:0<ε):
    Tendsto (fun T:NNReal=>(pathLaw S ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤T∧ε*Real.sqrt T < |ρ*((tagPosition S a t:ℝ)-taggedVelocity S ρ p*t)-(actualOrderRank S a t:ℝ)-actualCenteredHeight S ρ p a ⌊(taggedVelocity S ρ p-heightCharacteristic S ρ p)*t⌋ 0|}) atTop (𝓝 0):=by
  have H:=physicalRankHeightFunctional_limit ρ hρ hρ1 S p hp hS (fun z=>(hSym z).symm) K hK hZ hpos hgen hm (ε/4096) (by positivity)
  apply tendsto_order.2
  refine ⟨fun a ha=>False.elim (not_lt_of_ge (zero_le a) ha),?_⟩
  intro δ hδ
  have hE:∀ᶠ n:ℕ in atTop,(pathLaw S ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤heightScaleHorizon n∧(ε/4096)*(n:ℝ)^12 < |ρ*((tagPosition S a t:ℝ)-taggedVelocity S ρ p*t)-(actualOrderRank S a t:ℝ)-actualCenteredHeight S ρ p a ⌊(taggedVelocity S ρ p-heightCharacteristic S ρ p)*t⌋ 0|}<δ:=(tendsto_order.1 H).2 δ hδ
  obtain ⟨m,hm⟩:=eventually_atTop.1 hE
  filter_upwards [eventually_gt_atTop (max (1:NNReal) (heightScaleHorizon m))] with T hT
  obtain ⟨n,hnm,hnT,hnSq⟩:=heightHorizonCover T ((le_max_left _ _).trans_lt hT) m ((le_max_right _ _).trans_lt hT)
  have hthr:(ε/4096)*(n:ℝ)^12≤ε*Real.sqrt T:=by
    have H:=mul_le_mul_of_nonneg_left hnSq (show 0≤ε/4096 by positivity)
    convert H using 1 <;> ring
  apply lt_of_le_of_lt _ (hm n hnm)
  apply measure_mono
  rintro a ⟨t,ht,hh⟩
  exact ⟨t,ht.trans hnT,hthr.trans_lt hh⟩
#print axioms physicalRankHeightFunctional_allReal
end
end ASEP1D
