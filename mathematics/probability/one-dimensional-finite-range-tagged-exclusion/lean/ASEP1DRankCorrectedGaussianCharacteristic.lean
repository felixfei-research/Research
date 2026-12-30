import ASEP1DRankCylinderBracketL1LLN
import ASEPFiniteRangeMarkedCorrectedGaussianCharacteristic
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem rankCorrectedCylinder_gaussianCharacteristic (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (δ:ℝ) (hδ:0<δ) (hmem:∀z:ℤ,(|z|=1∨|z|=2)→z∈S) (hlow:∀z:ℤ,(|z|=1∨|z|=2)→δ≤p z)
    (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let M:=actualRankCorrectedCylinderMartingale S ρ p hp R F
    let c:=∫η,(rankCorrectedLineCylinder S hS p hp R L hR (by omega) hZ F hF).1 η∂palmMeasure ρ hρ hρ1
    ∃b:ℕ,0<b∧Tendsto (fun n:ℕ=>∫a,asepCharacteristicPhase (((n+b:ℕ):ℝ)⁻¹*(M (((n+b:ℕ)^2:ℕ):NNReal) a-M 0 a)) ∂μ)
      atTop (𝓝 (Real.exp (-(c/2)):ℂ)):=by
  dsimp only
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let M:=actualRankCorrectedCylinderMartingale S ρ p hp R F
  let G:=rankCorrectedLineCylinder S hS p hp R L hR (by omega) hZ F hF
  let B:=markedLineCylinderAdaptedIntegral S G
  let c:=∫η,G.1 η∂palmMeasure ρ hρ hρ1
  obtain ⟨C,hC,hBound⟩:=rankCorrectedCylinder_incrementBracket ρ hρ hρ1 S hS p hp R L hR (by omega) hZ F hF
  obtain ⟨b,hb⟩:=exists_nat_ge C
  let b':ℕ:=b+1
  let aScale:=fun n:ℕ=>((n+b':ℕ):ℝ)
  let N:=fun n:ℕ=>(n+b')^2
  let τ:=fun n j:ℕ=>(j:NNReal)
  let s:=fun n:ℕ=>(aScale n)⁻¹
  let K:=max C (c/2)
  have hR0(n:ℕ):1≤aScale n:=by unfold aScale b';exact_mod_cast (show 1≤n+(b+1) by omega)
  have hRp(n:ℕ):0<aScale n:=lt_of_lt_of_le zero_lt_one (hR0 n)
  have hRc(n:ℕ):C≤aScale n:=hb.trans (by unfold aScale b';exact_mod_cast (show b≤n+(b+1) by omega))
  have hN(n:ℕ):(N n:ℝ)=(aScale n)^2:=by unfold aScale N;norm_cast
  have hRN:Tendsto aScale atTop atTop:=by
    apply tendsto_atTop_mono (f:=fun n:ℕ=>(n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n;unfold aScale;change (n:ℝ)≤_;exact_mod_cast Nat.le_add_right n b'
  have hNt:Tendsto (fun n:ℕ=>(N n:ℝ)) atTop atTop:=by
    apply tendsto_atTop_mono (f:=aScale) _ hRN
    intro n
    rw [hN]
    nlinarith [hR0 n,sq_nonneg (aScale n-1)]
  have hs0(n:ℕ):0≤s n:=inv_nonneg.mpr (hRp n).le
  have hs:Tendsto s atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hRN
  have hScale(n:ℕ):(s n)^2*C/2≤1:=by
    unfold s
    have h1:0<aScale n:=hRp n
    have h2:1≤aScale n:=hR0 n
    have h3:C≤aScale n:=hRc n
    rw [inv_pow,←div_eq_inv_mul,div_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (aScale n-1)]
  have hSum(n:ℕ):(s n)^2*(N n:ℝ)*C/2≤K:=by
    rw [hN]
    have h:(s n)^2*(aScale n)^2=1:=by unfold s;field_simp [(hRp n).ne']
    rw [h,one_mul]
    exact (by unfold K; have h0:0≤C:=hC;exact (show C/2≤C by linarith).trans (le_max_left _ _))
  have h3:Tendsto (fun n:ℕ=>(N n:ℝ)*(s n)^3) atTop (𝓝 0):=by
    have he:∀n,(N n:ℝ)*(s n)^3=s n:=by intro n;rw [hN];unfold s;field_simp [(hRp n).ne']
    simpa only [he] using hs
  have h4:Tendsto (fun n:ℕ=>(N n:ℝ)*(s n)^4) atTop (𝓝 0):=by
    have he:∀n,(N n:ℝ)*(s n)^4=(s n)^2:=by intro n;rw [hN];unfold s;field_simp [(hRp n).ne']
    simpa only [he,zero_pow two_ne_zero] using hs.pow 2
  have hQ:c/2≤K:=le_max_right _ _
  have hK:0≤K:=hC.trans (le_max_left _ _)
  have hB0:∀ᵐa∂μ,B 0 a=0:=(actualRankCorrectedCylinderBracket_path S hS ρ hρ hρ1 p hp R L hR (by omega) hZ F hF).mono fun a ha=>ha.1
  have hNtNN:Tendsto (fun n:ℕ=>((N n:ℕ):NNReal)) atTop atTop:=NNReal.tendsto_coe_atTop.mp (by simpa using hNt)
  have H:= (rankCorrectedCylinder_bracketL1LLN ρ hρ hρ1 S hS hsym p hp hpos R L hR hL hZ δ hδ hmem hlow F hF).comp hNtNN
  have HB:Tendsto (fun n=>∫a,|(s n)^2/2*(B (τ n (N n)) a-B (τ n 0) a)-c/2| ∂μ) atTop (𝓝 0):=by
    have he:∀n,(∫a,|(s n)^2/2*(B (τ n (N n)) a-B (τ n 0) a)-c/2| ∂μ)=
      (1/2:ℝ)*(∫a,|(N n:ℝ)⁻¹*B ((N n:ℕ):NNReal) a-c| ∂μ):=by
      intro n
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hB0] with a ha
      change _=(1/2:ℝ)*_
      rw [show (N n:NNReal)=τ n (N n) by rfl,show τ n 0=0 by simp [τ],ha,sub_zero,hN]
      unfold s
      rw [inv_pow,show (aScale n^2)⁻¹/2*B (τ n (N n)) a-c/2=(1/2)*( (aScale n^2)⁻¹*B (τ n (N n)) a-c) by ring,abs_mul,abs_of_nonneg (by norm_num:0≤(1/2:ℝ))]
    have H':Tendsto (fun n=>|(0:ℝ)|+(1/2:ℝ)*(∫a,|(N n:ℝ)⁻¹*B ((N n:ℕ):NNReal) a-c| ∂μ)) atTop (𝓝 0):=by
      simpa [Function.comp_def,B,c,μ] using H.const_mul (1/2:ℝ)
    simpa only [he,abs_zero,zero_add] using H'
  have hτ:∀n,Monotone (τ n):=fun n i j hij=>by unfold τ;exact_mod_cast hij
  have hunit:∀n j,j<N n→τ n (j+1)-τ n j≤1:=by
    intro n j hj
    unfold τ
    push_cast
    simp
  have HH:=rankCorrectedCylinder_characteristicRow ρ hρ hρ1 S hS p hp hpos R L hR (by omega) hZ F hF C hC hBound N τ hτ hunit s hs0 K hK (c/2) hQ hScale hSum h3 h4 HB
  refine ⟨b',by unfold b';omega,?_⟩
  simpa [N,τ,s,aScale,M,μ,c] using HH

#print axioms rankCorrectedCylinder_gaussianCharacteristic
end
end ASEP1D
