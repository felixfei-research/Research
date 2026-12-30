import ASEP1DHeightTagWindow
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem heightPhysicalTagSubstitution_limit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0)
    (ε:ℝ) (he:0<ε):
    Tendsto (fun n:ℕ=>(pathLaw S ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤heightScaleHorizon n∧ε*(n:ℝ)^12 < |actualCenteredHeight S ρ p a (tagPosition S a t) t-actualCenteredHeight S ρ p a ⌊taggedVelocity S ρ p*t⌋ t|}) atTop (𝓝 0):=by
  let v:=taggedVelocity S ρ p
  obtain ⟨B,hB⟩:=exists_nat_gt |v|
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let e:=min ε (ρ/8)
  have he0:0<e:=lt_min he (by positivity)
  have he1:e≤1:=(min_le_right _ _).trans (by linarith)
  let E:=fun n:ℕ=>{a|∃t:NNReal,t≤heightScaleHorizon n∧(ρ/8)*(n:ℝ)^18 < |(actualOrderRank S a t:ℝ)|}
  let F:=fun n:ℕ=>{a|∃t:NNReal,t≤heightScaleHorizon n∧(ρ/8)*(n:ℝ)^18 < |actualCenteredHeight S ρ p a ⌊v*t⌋ t|}
  let G:=fun n:ℕ=>{ω|∃x y:ℤ,|x|≤heightScaleRadius n B∧|y|≤heightScaleRadius n B∧|(y:ℝ)-x|≤1*(n:ℝ)^18∧∃t:NNReal,t≤heightScaleHorizon n∧e*(n:ℝ)^12≤|actualCenteredHeight S ρ p ω y t-actualCenteredHeight S ρ p ω x t|}
  have hE:Tendsto (fun n=>μ (E n)) atTop (𝓝 0):=actualRank_scaleMaximal ρ hρ hρ1 S p hp hS hsym K hK hZ hpos hgen hm (ρ/8) (by positivity)
  have hF:Tendsto (fun n=>μ (F n)) atTop (𝓝 0):=heightTargetScale_limit S hS (fun z=>(hsym z).symm) ρ hρ hρ1 p hp hpos hgen K hK hZ v (ρ/8) (by positivity)
  have hG:Tendsto (fun n=>μ (G n)) atTop (𝓝 0):=heightSpatialGeneralScale_limit S hS (fun z=>(hsym z).symm) ρ hρ hρ1 p hp hpos K hK hZ B 18 12 (by decide) (by decide) 1 e (by norm_num) he0 he1
  have hEFG:Tendsto (fun n=>μ (E n)+μ (F n)+μ (G n)) atTop (𝓝 0):=by simpa using (hE.add hF).add hG
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hEFG
  · exact Filter.Eventually.of_forall fun _=>bot_le
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hn1:1≤n:=by omega
    have hn1':(1:ℝ)≤n:=by exact_mod_cast hn1
    have hn2':(2:ℝ)≤n:=by exact_mod_cast hn
    have hPow:(n:ℝ)^12≤(n:ℝ)^18:=pow_le_pow_right₀ hn1' (by decide)
    have hPow2:(2:ℝ)≤(n:ℝ)^18:=hn2'.trans (by simpa using pow_le_pow_right₀ hn1' (show 1≤18 by decide))
    have hSmall:e*(n:ℝ)^12≤(ρ/8)*(n:ℝ)^18:=mul_le_mul (min_le_right _ _) hPow (by positivity) (by positivity)
    apply le_trans (measure_mono_ae (t:=(E n∪F n)∪G n) ?_) ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))
    filter_upwards [heightRankInversionAE S hS ρ hρ hρ1 p hp] with a hRank
    rintro ⟨t,ht,ha⟩
    by_contra h
    have hR:|(actualOrderRank S a t:ℝ)|≤(ρ/8)*(n:ℝ)^18:=by
      by_contra! hR
      exact h (Or.inl (Or.inl ⟨t,ht,hR⟩))
    have hH:|actualCenteredHeight S ρ p a ⌊v*t⌋ t|≤(ρ/8)*(n:ℝ)^18:=by
      by_contra! hH
      exact h (Or.inl (Or.inr ⟨t,ht,hH⟩))
    have hY:=heightScaleTarget_support n B hn1 v hB.le t ht
    have hLoc:∀x:ℤ,|x-⌊v*t⌋|≤(n:ℤ)^18→
      |actualCenteredHeight S ρ p a x t-actualCenteredHeight S ρ p a ⌊v*t⌋ t|<e*(n:ℝ)^12:=by
      intro x hx
      have hxR:=heightScaleTarget_window n B hn1 v hB.le t ht x hx
      have hx':|((x:ℝ)-((⌊v*t⌋:ℤ):ℝ))|≤1*(n:ℝ)^18:=by simpa using (show |((x:ℝ)-((⌊v*t⌋:ℤ):ℝ))|≤(n:ℝ)^18 by exact_mod_cast hx)
      by_contra! hh
      exact h (Or.inr ⟨⌊v*t⌋,x,hY,hxR,hx',t,ht,hh⟩)
    have hD:0<(n:ℤ)^18:=by positivity
    have hb:0≤(ρ/8)*(n:ℝ)^18:=by positivity
    have hDB:3*((ρ/8)*(n:ℝ)^18)+ρ<ρ*((n:ℤ)^18:ℤ):=by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hPow2 hρ.le]
    have hX:=hRank t ((n:ℤ)^18) ((ρ/8)*(n:ℝ)^18) hD hb hDB hR hH (fun x hx=>(hLoc x hx).le.trans hSmall)
    have hFinal:=hLoc (tagPosition S a t) hX
    have hFinal':e*(n:ℝ)^12≤ε*(n:ℝ)^12:=mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    exact (not_lt_of_ge (hFinal.le.trans hFinal')) ha
#print axioms heightPhysicalTagSubstitution_limit
end
end ASEP1D
