import ASEP1DPhysicalTerminalUI
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem actualPhysicalTerminalL2Data (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let a:=taggedVelocity S ρ p-heightCharacteristic S ρ p
    let P:=fun t ω=>actualPhysicalCentered S ρ p ω t
    let Q:=fun t ω=>actualRankInitialProxy S ρ a ω t
    (∀t,MemLp (P t) 2 μ)∧(∀t,MemLp (Q t) 2 μ)∧
    (∀ᵐω∂μ,P 0 ω=Q 0 ω)∧
    Tendsto (fun t:NNReal=>(t:ℝ)⁻¹*(∫ω,(P t ω-Q t ω)^2∂μ)) atTop (𝓝 0):=by
  intro μ a P Q
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  obtain ⟨hM,hUI,hE⟩:=physicalTerminal_UI_and_proxyL2 ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm
  have hP0:∀ᵐω∂μ,P 0 ω=0:=by
    filter_upwards [tagPosition_initial S ρ hρ hρ1 p hp] with ω hw
    simp [P,actualPhysicalCentered,hw]
  have hQ0:∀ᵐω∂μ,Q 0 ω=0:=by
    filter_upwards [actualOrderRank_initial S ρ hρ hρ1 p hp] with ω hw
    simp [Q,actualRankInitialProxy,hw,initialRayClock,initialRaySum_zero]
  have hP(t:NNReal):MemLp (P t) 2 μ:=by
    by_cases ht:t=0
    · subst t
      have H:MemLp (fun _=> (0:ℝ)) 2 μ:=memLp_const _
      exact H.ae_eq (hP0.mono fun _ h=>h.symm)
    · have h:= (hM t).const_mul (Real.sqrt (t:ℝ))
      have hh:Real.sqrt (t:ℝ)≠0:=Real.sqrt_ne_zero'.2 (by exact_mod_cast pos_iff_ne_zero.mpr ht)
      convert h using 1
      ext ω
      change actualPhysicalCentered S ρ p ω t=Real.sqrt (t:ℝ)*((Real.sqrt (t:ℝ))⁻¹*actualPhysicalCentered S ρ p ω t)
      rw [←mul_assoc,mul_inv_cancel₀ hh,one_mul]
  have hQ(t:NNReal):MemLp (Q t) 2 μ:=by
    have H:=(actualRank_memLp S hS ρ hρ hρ1 p hp hpos t).add ((actualInitialRay_memLpFourth S hS ρ hρ hρ1 p hp a t).1.mono_exponent (show (2:ℝ≥0∞)≤4 by norm_num))
    simpa [Q,actualRankInitialProxy,Pi.add_apply] using H
  refine ⟨hP,hQ,?_,?_⟩
  · filter_upwards [hP0,hQ0] with ω h1 h2;rw [h1,h2]
  · apply hE.congr
    intro t
    change (∫ω,((Real.sqrt (t:ℝ))⁻¹*P t ω-(Real.sqrt (t:ℝ))⁻¹*Q t ω)^2∂μ)=(t:ℝ)⁻¹*(∫ω,(P t ω-Q t ω)^2∂μ)
    simp_rw [←mul_sub,mul_pow]
    rw [integral_const_mul,inv_pow,Real.sq_sqrt (NNReal.coe_nonneg _)]
#print axioms actualPhysicalTerminalL2Data
end
end ASEP1D
