import ASEPFiniteRangeMarkedCorrectedCharacteristicRow
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000

theorem asepFiniteRangeMarkedCorrectedGaussianCharacteristic (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let M:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g
    let c:=‖asepFiniteRangeWeightedRawTagArrowField ρ D p k+asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2
    ∃b:ℕ,0<b∧Tendsto (fun n:ℕ=>∫a,asepCharacteristicPhase (((n+b:ℕ):ℝ)⁻¹*(M (((n+b:ℕ)^2:ℕ):NNReal) a-M 0 a)) ∂μ)
      atTop (𝓝 (Real.exp (-(c/2)):ℂ)):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g
  let B:=asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g
  let C:=‖asepFiniteRangeMarkedWeightedCorrectedBracketObs D ρ p k V g‖
  let c:=‖asepFiniteRangeWeightedRawTagArrowField ρ D p k+asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2
  obtain ⟨b,hb⟩:=exists_nat_ge C
  let b':ℕ:=b+1
  let R:=fun n:ℕ=>((n+b':ℕ):ℝ)
  let N:=fun n:ℕ=>(n+b')^2
  let τ:=fun n j:ℕ=>(j:NNReal)
  let s:=fun n:ℕ=>(R n)⁻¹
  let K:=max C (c/2)
  have hR0(n:ℕ):1≤R n:=by unfold R b';exact_mod_cast (show 1≤n+(b+1) by omega)
  have hRp(n:ℕ):0<R n:=lt_of_lt_of_le zero_lt_one (hR0 n)
  have hRc(n:ℕ):C≤R n:=hb.trans (by unfold R b';exact_mod_cast (show b≤n+(b+1) by omega))
  have hN(n:ℕ):(N n:ℝ)=(R n)^2:=by unfold R N;norm_cast
  have hRN:Tendsto R atTop atTop:=by
    apply tendsto_atTop_mono (f:=fun n:ℕ=>(n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n;unfold R;change (n:ℝ)≤_;exact_mod_cast Nat.le_add_right n b'
  have hNt:Tendsto (fun n:ℕ=>(N n:ℝ)) atTop atTop:=by
    apply tendsto_atTop_mono (f:=R) _ hRN
    intro n
    rw [hN]
    nlinarith [hR0 n,sq_nonneg (R n-1)]
  have hs0(n:ℕ):0≤s n:=inv_nonneg.mpr (hRp n).le
  have hs:Tendsto s atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hRN
  have hScale(n:ℕ):(s n)^2*C/2≤1:=by
    unfold s
    have h1:0<R n:=hRp n
    have h2:1≤R n:=hR0 n
    have h3:C≤R n:=hRc n
    rw [inv_pow,←div_eq_inv_mul,div_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (R n-1)]
  have hSum(n:ℕ):(s n)^2*(N n:ℝ)*C/2≤K:=by
    rw [hN]
    have h:(s n)^2*(R n)^2=1:=by unfold s;field_simp [(hRp n).ne']
    rw [h,one_mul]
    exact (by unfold K; have h0:0≤C:=norm_nonneg _;exact (show C/2≤C by linarith).trans (le_max_left _ _))
  have h3:Tendsto (fun n:ℕ=>(N n:ℝ)*(s n)^3) atTop (𝓝 0):=by
    have he:∀n,(N n:ℝ)*(s n)^3=s n:=by intro n;rw [hN];unfold s;field_simp [(hRp n).ne']
    simpa only [he] using hs
  have h4:Tendsto (fun n:ℕ=>(N n:ℝ)*(s n)^4) atTop (𝓝 0):=by
    have he:∀n,(N n:ℝ)*(s n)^4=(s n)^2:=by intro n;rw [hN];unfold s;field_simp [(hRp n).ne']
    simpa only [he,zero_pow two_ne_zero] using hs.pow 2
  have hQ:c/2≤K:=le_max_right _ _
  have hK:0≤K:=(norm_nonneg _).trans (le_max_left _ _)
  have hB0:∀ᵐa∂μ,B 0 a=0:=(asepFiniteRangeMarkedWeightedCorrectedBracketContinuousMonotone D ρ hρ hρ1 p hp hpos k V g hg hR).mono fun a ha=>ha.1
  have H:= (asepFiniteRangeMarkedWeightedCorrectedBracketScalingL1 D hD ρ hρ hρ1 p hp hpos k V g hg hR).comp hNt
  have HB:Tendsto (fun n=>∫a,|(s n)^2/2*(B (τ n (N n)) a-B (τ n 0) a)-c/2| ∂μ) atTop (𝓝 0):=by
    have he:∀n,(∫a,|(s n)^2/2*(B (τ n (N n)) a-B (τ n 0) a)-c/2| ∂μ)=
      (1/2:ℝ)*(∫a,|(N n:ℝ)⁻¹*B ((N n:ℝ).toNNReal) a-c| ∂μ):=by
      intro n
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hB0] with a ha
      have ht:(N n:ℝ).toNNReal=τ n (N n):=by apply NNReal.eq;rw [Real.coe_toNNReal _ (by positivity)];simp [τ]
      rw [ht,show τ n 0=0 by simp [τ],ha,sub_zero,hN]
      unfold s
      rw [inv_pow,show (R n^2)⁻¹/2*B (τ n (N n)) a-c/2=(1/2)*( (R n^2)⁻¹*B (τ n (N n)) a-c) by ring,abs_mul,abs_of_nonneg (by norm_num:0≤(1/2:ℝ))]
    have H':Tendsto (fun n=>|(0:ℝ)|+(1/2:ℝ)*(∫a,|(N n:ℝ)⁻¹*B ((N n:ℝ).toNNReal) a-c| ∂μ)) atTop (𝓝 0):=by
      simpa [Function.comp_def,B,c,μ] using H.const_mul (1/2:ℝ)
    simpa only [he,abs_zero,zero_add] using H'
  have hτ:∀n,Monotone (τ n):=fun n i j hij=>by unfold τ;exact_mod_cast hij
  have hunit:∀n j,j<N n→τ n (j+1)-τ n j≤1:=by
    intro n j hj
    unfold τ
    push_cast
    simp
  have HH:=asepFiniteRangeMarkedCorrectedCharacteristicRowLimit D hD ρ hρ hρ1 p hp hpos k V g hg hR N τ hτ hunit s hs0 K hK (c/2) hQ hScale hSum h3 h4 HB
  refine ⟨b',by unfold b';omega,?_⟩
  simpa [N,τ,s,R,M,μ,c] using HH

#print axioms asepFiniteRangeMarkedCorrectedGaussianCharacteristic
end
end ASEPTwoPin
