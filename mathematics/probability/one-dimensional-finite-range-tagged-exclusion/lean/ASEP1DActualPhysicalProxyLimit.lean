import ASEP1DActualRankInitialProxyCharacteristic
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
def actualPhysicalCentered (S:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ) (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  ρ*((tagPosition S ω t:ℝ)-taggedVelocity S ρ p*t)
theorem actualPhysicalProxy_limit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0)
    (ε:ℝ) (he:0<ε):
    Tendsto (fun T:NNReal=>(pathLaw S ρ hρ hρ1 p hp)
      {ω|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ)< |actualPhysicalCentered S ρ p ω t-
          actualRankInitialProxy S ρ (taggedVelocity S ρ p-heightCharacteristic S ρ p) ω t|}) atTop (𝓝 0):=by
  let a:=taggedVelocity S ρ p-heightCharacteristic S ρ p
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let E:=fun T:NNReal=>{ω|∃t:NNReal,t≤T∧(ε/2)*Real.sqrt (T:ℝ)<
    |ρ*((tagPosition S ω t:ℝ)-taggedVelocity S ρ p*t)-(actualOrderRank S ω t:ℝ)-actualCenteredHeight S ρ p ω ⌊a*(t:ℝ)⌋ 0|}
  have hE:Tendsto (fun T=>μ (E T)) atTop (𝓝 0):=physicalRankHeightFunctional_allReal S hS (fun z=>(hsym z).symm) ρ hρ hρ1 p hp hpos hgen L hL hZ hm (ε/2) (by positivity)
  have hB:∀ᶠT:NNReal in atTop,1≤(ε/2)*Real.sqrt (T:ℝ):=by
    filter_upwards [eventually_ge_atTop (((2/ε)^2).toNNReal)] with T hT
    have H:((2/ε)^2:ℝ)≤(T:ℝ):=by
      have J:=NNReal.coe_le_coe.mpr hT
      simpa [Real.coe_toNNReal _ (sq_nonneg (2/ε))] using J
    have H1:=Real.sqrt_le_sqrt H
    rw [Real.sqrt_sq (by positivity:0≤2/ε)] at H1
    have J:=mul_le_mul_of_nonneg_left H1 (show 0≤ε/2 by positivity)
    convert J using 1
    field_simp [he.ne']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
  · exact Eventually.of_forall fun _=>bot_le
  · filter_upwards [hB] with T hT
    apply measure_mono_ae
    filter_upwards [actualInitialRayHeight_AE S hS ρ hρ hρ1 p hp a] with ω h
    rintro ⟨t,ht,hh⟩
    refine ⟨t,ht,?_⟩
    by_contra! H
    have J:=abs_add_le (ρ*((tagPosition S ω t:ℝ)-taggedVelocity S ρ p*t)-(actualOrderRank S ω t:ℝ)-actualCenteredHeight S ρ p ω ⌊a*(t:ℝ)⌋ 0)
      (actualCenteredHeight S ρ p ω ⌊a*(t:ℝ)⌋ 0-initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t))
    unfold actualPhysicalCentered actualRankInitialProxy at hh
    change ε*Real.sqrt (T:ℝ)< |ρ*((tagPosition S ω t:ℝ)-taggedVelocity S ρ p*t)-((actualOrderRank S ω t:ℝ)+initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t))| at hh
    rw [show ρ*((tagPosition S ω t:ℝ)-taggedVelocity S ρ p*t)-(actualOrderRank S ω t:ℝ)-actualCenteredHeight S ρ p ω ⌊a*(t:ℝ)⌋ 0+
      (actualCenteredHeight S ρ p ω ⌊a*(t:ℝ)⌋ 0-initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t))=
      ρ*((tagPosition S ω t:ℝ)-taggedVelocity S ρ p*t)-((actualOrderRank S ω t:ℝ)+initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t)) by ring] at J
    linarith [h t]
#print axioms actualPhysicalProxy_limit
end
end ASEP1D
