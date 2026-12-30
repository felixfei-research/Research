import ASEP1DLargeGapStopReadyLower
import ASEP1DCentralGapExitDriftAnyDirection
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem largeGapStop_readyLower_general (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (z₀:ℤ) (h1:z₀∈S) (hp1:0<p z₀)
    (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (a N K R Q:ℕ)
    (ha:2*L<(a:ℤ)) (haN:a≤N) (hNK:N<K) (hQ:a≤Q) (hR:(K:ℤ)+L≤R) (hR2:R≤2*K) (T:NNReal) (hT:0<T)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) B)
    (hinit:∀ᵐω∂(pathLaw S ρ hρ hρ1 p hp).restrict B,actualAmbientGapAdapted S 0 ω 0=N)
    (ε:ℝ) (hε:0<ε):
    ∀ᶠn:ℕ in atTop,
      (1-(N:ℝ)/K-(N:ℝ)*(2*K-N)/(p z₀*(T:ℝ)))*(pathLaw S ρ hρ hρ1 p hp).real B-
        ε*(1+1/(K:ℝ)+1/(p z₀*(T:ℝ)))≤
      ∫ω in B,anchorReadyIndicator Q (actualAmbientOrderEnvAdapted S (ambientMeshStopTime S (centralGapGoodSet a K) T n ω) ω) ∂pathLaw S ρ hρ hρ1 p hp:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hKR:K≤R:=by omega
  have hK:0<K:=by omega
  have hK0:0<(K:ℝ):=by exact_mod_cast hK
  have hT0:0<(T:ℝ):=by exact_mod_cast hT
  have hPT:0<p z₀*(T:ℝ):=mul_pos hp1 hT0
  have hB' :∀ᵐω∂μ.restrict B,a≤actualAmbientGapAdapted S 0 ω 0∧actualAmbientGapAdapted S 0 ω 0<K:=by
    filter_upwards [hinit] with ω hω
    rw [hω]
    exact ⟨haN,hNK⟩
  have hD1:∀η,labTwoSided η→η∈centralGapGoodSet a K→ orderEnvGenerator S p (R:ℤ) L (centralGapClipped R) η≤ -0:=by
    intro η hη hG
    change a≤gapSequence η 0∧gapSequence η 0<K at hG
    rw [neg_zero]
    exact centralGapExit_linearGenerator S p hp hS K R L hL hR hZ η hη (by omega) (by omega)
  have hD2:∀η,labTwoSided η→η∈centralGapGoodSet a K→ orderEnvGenerator S p (R:ℤ) L (centralGapExitQuadratic K R) η≤ -p z₀:=by
    intro η hη hG
    change a≤gapSequence η 0∧gapSequence η 0<K at hG
    exact centralGapExit_generator_general S p hp hS z₀ h1 K R L hL hR hZ η hη (by omega) (by omega)
  have hE1:=centralGap_stoppedExpectation_bound S hS ρ hρ hρ1 p hp hpos (R:ℤ) L (by positivity) (by omega) hZ
    (centralGapClipped R) (centralGapClipped_support R) (centralGapClipped_measurable R) R (centralGapClipped_bound R)
    a K T 0 (by norm_num) hD1 B hB ε hε
  have hE2:=centralGap_stoppedExpectation_bound S hS ρ hρ hρ1 p hp hpos (R:ℤ) L (by positivity) (by omega) hZ
    (centralGapExitQuadratic K R) (centralGapExitQuadratic_support K R) (centralGapExitQuadratic_measurable K R) (R*(2*K+R):ℝ) (centralGapExitQuadratic_bounded K R)
    a K T (p z₀) hp1.le hD2 B hB ε hε
  have hE3:=largeGapStop_readyDefectIntegral S hS ρ hρ hρ1 p hp L hL hZ a K R Q ha hQ hKR hK T hT B hB' ε hε
  have hInit1: (fun ω=>centralGapClipped R (actualAmbientOrderEnvAdapted S 0 ω)) =ᵐ[μ.restrict B] fun _=>(N:ℝ):=by
    filter_upwards [hinit,ae_restrict_of_ae (actualAmbientOrderEnv_twoSidedAE S hS ρ hρ hρ1 p hp)] with ω hω hTwo
    rw [centralGapClipped_exact R _ (hTwo 0)]
    change gapSequence (actualAmbientOrderEnvAdapted S 0 ω) 0=N at hω
    rw [hω,min_eq_right (by omega)]
  have hInit2: (fun ω=>centralGapExitQuadratic K R (actualAmbientOrderEnvAdapted S 0 ω)) =ᵐ[μ.restrict B] fun _=>(N:ℝ)*(2*K-N):=by
    filter_upwards [hInit1] with ω hω
    change centralGapClipped R (actualAmbientOrderEnvAdapted S 0 ω)=(N:ℝ) at hω
    unfold centralGapExitQuadratic
    rw [hω]
  have hIB1:(∫ω in B,centralGapClipped R (actualAmbientOrderEnvAdapted S 0 ω)∂μ)= (N:ℝ)*μ.real B:=by
    rw [integral_congr_ae hInit1,integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,mul_comm];rfl
  have hIB2:(∫ω in B,centralGapExitQuadratic K R (actualAmbientOrderEnvAdapted S 0 ω)∂μ)= (N:ℝ)*(2*K-N)*μ.real B:=by
    rw [integral_congr_ae hInit2,integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,mul_comm];rfl
  filter_upwards [hE1,hE2,hE3] with n hA hB2 hC
  change _≤_ at hC
  rw [zero_mul,add_zero,hIB1] at hA
  rw [hIB2] at hB2
  have hnon:(0:ℝ)≤∫ω in B,centralGapExitQuadratic K R (actualAmbientOrderEnvAdapted S (ambientMeshStopTime S (centralGapGoodSet a K) T n ω) ω) ∂μ:=by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae (actualAmbientOrderEnv_twoSidedAE S hS ρ hρ hρ1 p hp)] with ω hTwo
    let η:=actualAmbientOrderEnvAdapted S (ambientMeshStopTime S (centralGapGoodSet a K) T n ω) ω
    change 0≤centralGapExitQuadratic K R η
    unfold centralGapExitQuadratic
    rw [centralGapClipped_exact R η (hTwo _)]
    apply mul_nonneg (by positivity)
    have hmin:min R (gapSequence η 0)≤R:=min_le_left _ _
    exact sub_nonneg.mpr (by exact_mod_cast hmin.trans hR2)
  have hA':(∫ω in B,centralGapClipped R (actualAmbientOrderEnvAdapted S (ambientMeshStopTime S (centralGapGoodSet a K) T n ω) ω) ∂μ)/(K:ℝ)≤((N:ℝ)*μ.real B+ε)/(K:ℝ):=div_le_div_of_nonneg_right hA hK0.le
  have hB':(∫ω in B,(ambientMeshStopTime S (centralGapGoodSet a K) T n ω:ℝ)∂μ)/(T:ℝ)≤((N:ℝ)*(2*K-N)*μ.real B+ε)/(p z₀*(T:ℝ)):=by
    rw [le_div_iff₀ hPT]
    have H:p z₀*(∫ω in B,(ambientMeshStopTime S (centralGapGoodSet a K) T n ω:ℝ)∂μ)≤(N:ℝ)*(2*K-N)*μ.real B+ε:=by linarith
    calc
      _=p z₀*(∫ω in B,(ambientMeshStopTime S (centralGapGoodSet a K) T n ω:ℝ)∂μ):=by field_simp
      _≤_:=H
  change _ ≤ ∫ω in B,anchorReadyIndicator Q (actualAmbientOrderEnvAdapted S (ambientMeshStopTime S (centralGapGoodSet a K) T n ω) ω) ∂μ
  change μ.real B-_ -_ -_≤ε at hC
  rw [add_div] at hA' hB'
  have e:(1-(N:ℝ)/K-(N:ℝ)*(2*K-N)/(p z₀*(T:ℝ)))*μ.real B-ε*(1+1/(K:ℝ)+1/(p z₀*(T:ℝ)))=
    μ.real B-((N:ℝ)*μ.real B/K+ε/K)-((N:ℝ)*(2*K-N)*μ.real B/(p z₀*(T:ℝ))+ε/(p z₀*(T:ℝ)))-ε:=by ring
  rw [e]
  linarith
#print axioms largeGapStop_readyLower_general
end
end ASEP1D
