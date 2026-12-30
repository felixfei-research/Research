import ASEP1DHeightInitialScale
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
theorem heightTargetScale_limit (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K) (v ε:ℝ) (he:0<ε):
    Tendsto (fun n:ℕ=>(pathLaw S ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤heightScaleHorizon n∧ε*(n:ℝ)^18 < |actualCenteredHeight S ρ p a ⌊v*t⌋ t|}) atTop (𝓝 0):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let E:=fun n:ℕ=>{a|∃t:NNReal,t≤heightScaleHorizon n∧(ε/2)*(n:ℝ)^12 < |heightOffCharacteristicDifference S p ρ v a t|}
  let F:=fun n:ℕ=>{a|∃t:NNReal,t≤heightScaleHorizon n∧(ε/2)*(n:ℝ)^18 < |actualCenteredHeight S ρ p a ⌊(v-heightCharacteristic S ρ p)*t⌋ 0|}
  have hE:Tendsto (fun n=>μ (E n)) atTop (𝓝 0):=heightOffCharacteristic_scaleLimit S hS hSym ρ hρ hρ1 p hp hpos hgen K hK hZ v (ε/2) (by positivity)
  have hF:Tendsto (fun n=>μ (F n)) atTop (𝓝 0):=heightInitialScale_limit S hS hSym ρ hρ hρ1 p hp hpos K hK hZ (v-heightCharacteristic S ρ p) (ε/2) (by positivity)
  have hEF:Tendsto (fun n=>μ (E n)+μ (F n)) atTop (𝓝 0):=by simpa using hE.add hF
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hEF
  · exact Filter.Eventually.of_forall fun _=>bot_le
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    apply le_trans (measure_mono (t:=E n∪F n) ?_) (measure_union_le _ _)
    rintro a ⟨t,ht,ha⟩
    by_contra h
    have h1:|heightOffCharacteristicDifference S p ρ v a t|≤(ε/2)*(n:ℝ)^12:=by
      by_contra! h1
      exact h (Or.inl ⟨t,ht,h1⟩)
    have h2:|actualCenteredHeight S ρ p a ⌊(v-heightCharacteristic S ρ p)*t⌋ 0|≤(ε/2)*(n:ℝ)^18:=by
      by_contra! h2
      exact h (Or.inr ⟨t,ht,h2⟩)
    have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
    have hP:(n:ℝ)^12≤(n:ℝ)^18:=pow_le_pow_right₀ hn1 (by decide)
    have h1':|heightOffCharacteristicDifference S p ρ v a t|≤(ε/2)*(n:ℝ)^18:=h1.trans (mul_le_mul_of_nonneg_left hP (by positivity))
    have H:=abs_add_le (heightOffCharacteristicDifference S p ρ v a t) (actualCenteredHeight S ρ p a ⌊(v-heightCharacteristic S ρ p)*t⌋ 0)
    unfold heightOffCharacteristicDifference at H h1'
    rw [sub_add_cancel] at H
    linarith
#print axioms heightTargetScale_limit
end
end ASEP1D
