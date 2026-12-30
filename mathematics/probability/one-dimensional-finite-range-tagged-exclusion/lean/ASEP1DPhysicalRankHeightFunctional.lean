import ASEP1DHeightPhysicalTagSubstitution
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2800000
theorem physicalRankHeightFunctional_limit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0)
    (ε:ℝ) (he:0<ε):
    Tendsto (fun n:ℕ=>(pathLaw S ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤heightScaleHorizon n∧ε*(n:ℝ)^12 < |ρ*((tagPosition S a t:ℝ)-taggedVelocity S ρ p*t)-
        (actualOrderRank S a t:ℝ)-actualCenteredHeight S ρ p a ⌊(taggedVelocity S ρ p-heightCharacteristic S ρ p)*t⌋ 0|}) atTop (𝓝 0):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let v:=taggedVelocity S ρ p
  let E:=fun n:ℕ=>{a|∃t:NNReal,t≤heightScaleHorizon n∧(ε/2)*(n:ℝ)^12 < |actualCenteredHeight S ρ p a (tagPosition S a t) t-actualCenteredHeight S ρ p a ⌊v*t⌋ t|}
  let F:=fun n:ℕ=>{a|∃t:NNReal,t≤heightScaleHorizon n∧(ε/2)*(n:ℝ)^12 < |heightOffCharacteristicDifference S p ρ v a t|}
  have hE:Tendsto (fun n=>μ (E n)) atTop (𝓝 0):=heightPhysicalTagSubstitution_limit ρ hρ hρ1 S p hp hS hsym K hK hZ hpos hgen hm (ε/2) (by positivity)
  have hF:Tendsto (fun n=>μ (F n)) atTop (𝓝 0):=heightOffCharacteristic_scaleLimit S hS (fun z=>(hsym z).symm) ρ hρ hρ1 p hp hpos hgen K hK hZ v (ε/2) (by positivity)
  have hEF:Tendsto (fun n=>μ (E n)+μ (F n)) atTop (𝓝 0):=by simpa using hE.add hF
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hEF
  · exact Filter.Eventually.of_forall fun _=>bot_le
  · apply Filter.Eventually.of_forall
    intro n
    apply le_trans (measure_mono_ae (t:=E n∪F n) ?_) (measure_union_le _ _)
    filter_upwards [actualCenteredRankHeightAE S hS ρ hρ hρ1 p hp] with a hRank
    rintro ⟨t,ht,ha⟩
    by_contra h
    have h1:|actualCenteredHeight S ρ p a (tagPosition S a t) t-actualCenteredHeight S ρ p a ⌊v*t⌋ t|≤(ε/2)*(n:ℝ)^12:=by
      by_contra! h1
      exact h (Or.inl ⟨t,ht,h1⟩)
    have h2:|heightOffCharacteristicDifference S p ρ v a t|≤(ε/2)*(n:ℝ)^12:=by
      by_contra! h2
      exact h (Or.inr ⟨t,ht,h2⟩)
    have H:=abs_add_le (actualCenteredHeight S ρ p a (tagPosition S a t) t-actualCenteredHeight S ρ p a ⌊v*t⌋ t) (heightOffCharacteristicDifference S p ρ v a t)
    unfold heightOffCharacteristicDifference at H
    rw [show actualCenteredHeight S ρ p a (tagPosition S a t) t-actualCenteredHeight S ρ p a ⌊v*t⌋ t+
      (actualCenteredHeight S ρ p a ⌊v*t⌋ t-actualCenteredHeight S ρ p a ⌊(v-heightCharacteristic S ρ p)*t⌋ 0)=
      actualCenteredHeight S ρ p a (tagPosition S a t) t-actualCenteredHeight S ρ p a ⌊(v-heightCharacteristic S ρ p)*t⌋ 0 by ring] at H
    rw [hRank t,add_sub_cancel_left] at ha
    unfold heightOffCharacteristicDifference at h2
    change ε*(n:ℝ)^12 < |actualCenteredHeight S ρ p a (tagPosition S a t) t-actualCenteredHeight S ρ p a ⌊(v-heightCharacteristic S ρ p)*t⌋ 0| at ha
    linarith
#print axioms physicalRankHeightFunctional_limit
end
end ASEP1D
