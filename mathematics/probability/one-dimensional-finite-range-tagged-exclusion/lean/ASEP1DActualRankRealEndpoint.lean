import ASEP1DActualRankTerminalUI
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem actualRank_realEndpointL1 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0) (t:NNReal):
    Tendsto (fun r:ℝ=>∫ω,|r⁻¹*(actualOrderRank S ω ((r^2).toNNReal*t):ℝ)-
      (⌊r⌋₊:ℝ)⁻¹*(actualOrderRank S ω (((⌊r⌋₊^2:ℕ):NNReal)*t):ℝ)|∂pathLaw S ρ hρ hρ1 p hp) atTop (𝓝 0):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  by_cases hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b
  · have hControl:=rankControlAll_exists S p hp hS hgen hdiv L (by omega) hZ 1 (by norm_num)
    obtain ⟨j,F,hJ,M,hJoint,hN,hNL,hM,hCad,hTerm,hFunc⟩:=actualRankFunctionalTerminalKV_general ρ hρ hρ1 S p hp 1 (by norm_num) hControl hS hsym L hL hZ hpos hm
    choose R hR hFR using fun n=>(F n).2.2.2
    have hR':∀n,0≤R n∧orderPhysicalSupport (R n) (F n).1:=fun n=>⟨hR n,hFR n⟩
    let N:=fun t ω=>actualRankMartingale S p hp t ω+M t ω
    let F0:=fun t ω=>(actualOrderRank S ω t:ℝ)
    let σ:=‖rankRawArrowVector ρ hρ hρ1 S p L hZ+j‖^2
    have hLim:∀t,∃hG:MemLp (M t) 2 μ,Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L (by omega) hZ (F n) t) atTop (𝓝 (hG.toLp _)):=fun t=>⟨(hM t).choose,(hM t).choose_spec.1⟩
    obtain ⟨hN0,hE,hD⟩:=rankCompleted_terminalEnergy ρ hρ hρ1 S hS p hp hpos L (by omega) hZ j F R hR' hJ M hLim hN
    have hF:∀t,MemLp (F0 t) 2 μ:=actualRank_memLp S hS ρ hρ hρ1 p hp hpos
    have h0:∀ᵐω∂μ,F0 0 ω=N 0 ω:=by
      filter_upwards [hN0,actualOrderRank_initial S ρ hρ hρ1 p hp] with ω hN hF
      change (actualOrderRank S ω 0:ℝ)=_
      change N 0 ω=0 at hN
      rw [hF,hN];norm_num
    exact asepGenericRealScalePhysicalEndpoint μ F0 N hF hNL h0 hTerm σ (by positivity) hE hD t
  · have hNear:=generating_singleLength_nearest S p hS hgen hdiv
    have hZero:=nearest_rankZeroAllAE S hS ρ hρ hρ1 p hp hpos hNear
    have H(r:ℝ):(∫ω,|r⁻¹*(actualOrderRank S ω ((r^2).toNNReal*t):ℝ)-(⌊r⌋₊:ℝ)⁻¹*(actualOrderRank S ω (((⌊r⌋₊^2:ℕ):NNReal)*t):ℝ)|∂μ)=0:=by
      rw [←integral_zero]
      apply integral_congr_ae
      filter_upwards [hZero] with ω hw
      simp [hw]
    change Tendsto (fun r:ℝ=>∫ω,|r⁻¹*(actualOrderRank S ω ((r^2).toNNReal*t):ℝ)-(⌊r⌋₊:ℝ)⁻¹*(actualOrderRank S ω (((⌊r⌋₊^2:ℕ):NNReal)*t):ℝ)|∂μ) atTop (𝓝 0)
    simp_rw [H]
    exact tendsto_const_nhds
#print axioms actualRank_realEndpointL1
end
end ASEP1D
