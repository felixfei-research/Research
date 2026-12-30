import ASEP1DPhysicalVarianceParameter
import ASEP1DRankInitialProxyCovariance
import ASEP1DGenericAsymptoticRealCovariance
import ASEP1DGenericDiffusiveErrorScaling
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 7000000
theorem actualPhysical_allTimeCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let a:=taggedVelocity S ρ p-heightCharacteristic S ρ p
    let P:=fun t ω=>actualPhysicalCentered S ρ p ω t
    ∃σ:ℝ,0≤σ∧
      (∀s t:NNReal,Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫ω,P (T*s) ω*P (T*t) ω∂μ)) atTop
        (𝓝 (((min s t:NNReal):ℝ)*(σ+ρ*(1-ρ)*|a|))))∧
      (∀M:ℕ,∀k:ℕ→ℝ,∀w:ℕ→NNReal,
      let T:=fun i=>∑j∈Finset.range i,w j
      Tendsto (fun r:ℝ=>∫ω,asepCharacteristicPhase (r⁻¹*(∑i∈Finset.range M,k i*
        (P ((r^2).toNNReal*T (i+1)) ω-P ((r^2).toNNReal*T i) ω)))∂μ)
      atTop (𝓝 (Real.exp (-(∑i∈Finset.range M,(w i:ℝ)*(k i)^2*(σ+ρ*(1-ρ)*|a|))/2):ℂ))):=by
  intro μ a P
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  obtain ⟨σ,hσ,N,hN,hNL,hN0,hE,hD,hRank,hChar⟩:=actualRankInitialProxy_jointCharacteristic_martingaleData ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm a
  obtain ⟨σ',hσ',hChar'⟩:=actualPhysical_jointRealScale ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm
  have hEq:σ=σ':=by
    apply physicalVarianceParameter_unique ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm σ σ'
    · have H:=hChar 1 (fun _=>1) (fun _=>1) (fun _=>le_rfl)
      simpa [Finset.sum_range_succ, a] using H
    · have H:=hChar' 1 (fun _=>1) (fun _=>1)
      simpa [Finset.sum_range_succ,a] using H
  subst σ'
  refine ⟨σ,hσ,?_,hChar'⟩
  let Q:=fun t ω=>actualRankInitialProxy S ρ a ω t
  let G:=fun t ω=>N t ω+initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t)
  let c:=σ+ρ*(1-ρ)*|a|
  have hc:0≤c:=add_nonneg hσ (mul_nonneg (mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le)) (abs_nonneg _))
  obtain ⟨hPL,hQL,h0,hPQ⟩:=actualPhysicalTerminalL2Data ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm
  have hGL(t:NNReal):MemLp (G t) 2 μ:=(hNL t).add ((actualInitialRay_memLpFourth S hS ρ hρ hρ1 p hp a t).1.mono_exponent (by norm_num))
  have hQG:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫ω,(Q T ω-G T ω)^2∂μ)) atTop (𝓝 0):=by
    apply hRank.congr
    intro T
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun ω=>by unfold Q G actualRankInitialProxy;ring
  have hPG:=genericDiffusiveL2Error_add μ P Q G hPL hQL hGL hPQ hQG
  have hPG0:∀ᵐω∂μ,P 0 ω=G 0 ω:=by
    filter_upwards [h0,hN0,actualOrderRank_initial S ρ hρ hρ1 p hp] with ω hPQ' hN' hRank0
    change P 0 ω=Q 0 ω at hPQ'
    rw [hPQ']
    unfold Q G actualRankInitialProxy
    rw [hRank0,hN'];norm_num
  have hGC(s t:NNReal):(∫ω,G s ω*G t ω∂μ)=((min s t:NNReal):ℝ)*σ+ρ*(1-ρ)*(initialRayClock a (min s t):ℝ):=
    rankInitialMartingaleProxy_covariance ρ hρ hρ1 S p hp hS N σ hN hNL hN0 hE hD a s t
  have hGCscale(s t:NNReal):Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫ω,G (T*s) ω*G (T*t) ω∂μ)) atTop (𝓝 (((min s t:NNReal):ℝ)*c)):=by
    have H:=initialRayClock_randomTimeScale a (min s t)
    have H':Tendsto (fun T:NNReal=>((min s t:NNReal):ℝ)*σ+ρ*(1-ρ)*((T:ℝ)⁻¹*(initialRayClock a (T*min s t):ℝ))) atTop (𝓝 (((min s t:NNReal):ℝ)*c)):=by
      convert (tendsto_const_nhds.add (H.const_mul (ρ*(1-ρ)))) using 2 <;> unfold c <;> ring
    apply H'.congr'
    filter_upwards [eventually_gt_atTop (0:NNReal)] with T hT
    rw [hGC,←mul_min_of_nonneg _ _ (zero_le T)]
    push_cast
    field_simp [(show (T:ℝ)≠0 by exact_mod_cast hT.ne')]
    <;> ring
  intro s t
  let Ps:=fun T ω=>P (T*s) ω
  let Pt:=fun T ω=>P (T*t) ω
  let Gs:=fun T ω=>G (T*s) ω
  let Gt:=fun T ω=>G (T*t) ω
  have hS2:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫ω,(Gs T ω)^2∂μ)) atTop (𝓝 ((s:ℝ)*c)):=by simpa [Gs,pow_two] using hGCscale s s
  have hT2:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫ω,(Gt T ω)^2∂μ)) atTop (𝓝 ((t:ℝ)*c)):=by simpa [Gt,pow_two] using hGCscale t t
  exact genericAsymptoticRealL2CovarianceTransfer μ Ps Pt Gs Gt (fun _=>hPL _) (fun _=>hPL _) (fun _=>hGL _) (fun _=>hGL _) _ _ _
    (mul_nonneg (NNReal.coe_nonneg _) hc) (mul_nonneg (NNReal.coe_nonneg _) hc) hS2 hT2 (hGCscale s t)
    (genericDiffusiveL2Error_scale μ P G hPG0 hPG s) (genericDiffusiveL2Error_scale μ P G hPG0 hPG t)
#print axioms actualPhysical_allTimeCovariance
end
end ASEP1D
