import ASEP1DRankInitialProxyMartingaleData
import ASEP1DActualPhysicalJointRealScale
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
theorem physicalVarianceParameter_unique (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0)
    (σ σ':ℝ)
    (hC:
      let a:=taggedVelocity S ρ p-heightCharacteristic S ρ p
      let Q:=actualRankInitialProxy S ρ a
      Tendsto (fun n:ℕ=>∫ω,asepCharacteristicPhase ((n:ℝ)⁻¹*(Q ω (((n^2:ℕ):NNReal)*1)-Q ω 0))∂pathLaw S ρ hρ hρ1 p hp) atTop (𝓝 (Real.exp (-(σ+ρ*(1-ρ)*|a|)/2):ℂ)))
    (hP:
      let a:=taggedVelocity S ρ p-heightCharacteristic S ρ p
      let P:=actualPhysicalCentered S ρ p
      Tendsto (fun r:ℝ=>∫ω,asepCharacteristicPhase (r⁻¹*(P ω ((r^2).toNNReal*1)-P ω 0))∂pathLaw S ρ hρ hρ1 p hp) atTop (𝓝 (Real.exp (-(σ'+ρ*(1-ρ)*|a|)/2):ℂ))):
    σ=σ':=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let a:=taggedVelocity S ρ p-heightCharacteristic S ρ p
  let P:=fun t ω=>actualPhysicalCentered S ρ p ω t
  let Q:=fun t ω=>actualRankInitialProxy S ρ a ω t
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  obtain ⟨hPL,hQL,h0,hE⟩:=actualPhysicalTerminalL2Data ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm
  let A:=fun n:ℕ=>fun ω=>(n:ℝ)⁻¹*(P (((n^2:ℕ):NNReal)*1) ω-P 0 ω)
  let B:=fun n:ℕ=>fun ω=>(n:ℝ)⁻¹*(Q (((n^2:ℕ):NNReal)*1) ω-Q 0 ω)
  have hB:Tendsto (fun n=>∫ω,asepCharacteristicPhase (B n ω)∂μ) atTop (𝓝 (Real.exp (-(σ+ρ*(1-ρ)*|a|)/2):ℂ)):=hC
  have hA:Tendsto (fun n=>∫ω,asepCharacteristicPhase (A n ω)∂μ) atTop (𝓝 (Real.exp (-(σ'+ρ*(1-ρ)*|a|)/2):ℂ)):=by
    have H:=hP.comp (show Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)
    have htime(n:ℕ):(((n:ℝ)^2).toNNReal)=((n^2:ℕ):NNReal):=by exact_mod_cast (Real.coe_toNNReal _ (sq_nonneg (n:ℝ)))
    simpa [A,P,htime,Function.comp_def] using H
  have hAL(n:ℕ):MemLp (A n) 2 μ:=((hPL _).sub (hPL _)).const_mul _
  have hBL(n:ℕ):MemLp (B n) 2 μ:=((hQL _).sub (hQL _)).const_mul _
  have hDiff:Tendsto (fun n=>∫ω,|A n ω-B n ω|∂μ) atTop (𝓝 0):=by
    have H:=asepGenericScaledEndpointL1 μ P Q hPL hQL h0 hE 1
    apply H.congr
    intro n
    apply integral_congr_ae
    filter_upwards [h0] with ω h
    unfold A B
    change P 0 ω=Q 0 ω at h
    rw [h]
    congr 1
    ring
  have hCharDiff:Tendsto (fun n=>‖(∫ω,asepCharacteristicPhase (A n ω)∂μ)-(∫ω,asepCharacteristicPhase (B n ω)∂μ)‖) atTop (𝓝 0):=by
    apply squeeze_zero (fun _=>norm_nonneg _) _ hDiff
    intro n
    exact asepGenericCharacteristicIntegralDistance μ _ _ (hAL n).aestronglyMeasurable (hBL n).aestronglyMeasurable (((hAL n).sub (hBL n)).integrable (by norm_num)).abs
  have hEq:=tendsto_nhds_unique (hA.sub hB) (tendsto_zero_iff_norm_tendsto_zero.mpr hCharDiff)
  have hEq' := sub_eq_zero.mp hEq
  have hR:Real.exp (-(σ'+ρ*(1-ρ)*|a|)/2)=Real.exp (-(σ+ρ*(1-ρ)*|a|)/2):=Complex.ofReal_injective hEq'
  have H:=Real.exp_injective hR
  linarith
#print axioms physicalVarianceParameter_unique
end
end ASEP1D
