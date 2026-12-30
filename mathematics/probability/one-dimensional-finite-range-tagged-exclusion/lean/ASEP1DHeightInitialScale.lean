import ASEP1DHeightSpatialGeneralLimit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
theorem heightInitialOrigin_zero (S:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
  actualCenteredHeight S ρ p a 0 0=0:=by
  simp [actualCenteredHeight,actualAnchoredCurrent,actualNetCurrent_initial,labIntervalCount,orderedIntervalCount_same]
theorem heightInitialScale_limit (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K) (v ε:ℝ) (he:0<ε):
    Tendsto (fun n:ℕ=>(pathLaw S ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤heightScaleHorizon n∧ε*(n:ℝ)^18 < |actualCenteredHeight S ρ p a ⌊v*t⌋ 0|}) atTop (𝓝 0):=by
  obtain ⟨B,hB⟩:=exists_nat_gt |v|
  let e:=min ε 1
  have he0:0<e:=lt_min he (by norm_num)
  have he1:e≤1:=min_le_right _ _
  let D:ℝ:=2*(B:ℝ)+2
  have hD:1≤D:=by unfold D; linarith [Nat.cast_nonneg (α:=ℝ) B]
  have H:=heightSpatialGeneralScale_limit S hS hSym ρ hρ hρ1 p hp hpos K hK hZ B 24 18 (by decide) (by decide) D e hD he0 he1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · exact Filter.Eventually.of_forall fun _=>bot_le
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    apply measure_mono
    rintro a ⟨t,ht,ha⟩
    have hR:0≤heightScaleRadius n B:=by unfold heightScaleRadius;positivity
    have hy:=heightScaleTarget_support n B hn v hB.le t ht
    refine ⟨0,⌊v*t⌋,by simpa using hR,hy,?_,0,zero_le _,?_⟩
    · simp only [Int.cast_zero,sub_zero]
      have hy':|((⌊v*t⌋:ℤ):ℝ)|≤((heightScaleRadius n B:ℤ):ℝ):=by exact_mod_cast hy
      convert hy' using 1
      unfold heightScaleRadius D
      push_cast
      ring
    · rw [heightInitialOrigin_zero,sub_zero]
      exact (mul_le_mul_of_nonneg_right (min_le_left ε 1) (by positivity)).trans ha.le
#print axioms heightInitialOrigin_zero
#print axioms heightInitialScale_limit
end
end ASEP1D
