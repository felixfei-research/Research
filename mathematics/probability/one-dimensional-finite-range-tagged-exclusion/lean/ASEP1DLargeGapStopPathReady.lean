import ASEP1DGridStopProperties
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem largeGapStop_readyDefectAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (a K R Q:ℕ)
    (ha:2*L<(a:ℤ)) (hQ:a≤Q) (hR:K≤R) (hK:0<K) (T:NNReal) (hT:0<T)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:∀ᵐω∂(pathLaw S ρ hρ hρ1 p hp).restrict B,a≤actualAmbientGapAdapted S 0 ω 0∧actualAmbientGapAdapted S 0 ω 0<K):
    ∀ᵐω∂(pathLaw S ρ hρ hρ1 p hp).restrict B,∀ᶠn:ℕ in atTop,
      1-(anchorReadyIndicator Q (actualAmbientOrderEnvAdapted S (ambientMeshStopTime S (centralGapGoodSet a K) T n ω) ω))-
        centralGapClipped R (actualAmbientOrderEnvAdapted S (ambientMeshStopTime S (centralGapGoodSet a K) T n ω) ω)/(K:ℝ)-
        (ambientMeshStopTime S (centralGapGoodSet a K) T n ω:ℝ)/(T:ℝ)≤0:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  filter_upwards [hB,ae_restrict_of_ae (actualGap_meshJumpBound_eventuallyAE S hS ρ hρ hρ1 p hp L (by omega) hZ T),
    ae_restrict_of_ae (actualAmbientOrderEnv_twoSidedAE S hS ρ hρ hρ1 p hp)] with ω hb hd hTwo
  filter_upwards [hd] with n hn
  let τ:=rankMeshTime 0 (rankMeshWidth 0 T n)
  let f:=fun i=>actualAmbientGapAdapted S (τ i) ω 0
  let good:=fun i (_:Unit)=>a≤f i∧f i<K
  let j:=gridStop good (n+1) ()
  let η:=actualAmbientOrderEnvAdapted S (τ j) ω
  have htime:ambientMeshStopTime S (centralGapGoodSet a K) T n ω=τ j:=by
    unfold ambientMeshStopTime meshStopTime τ j good f centralGapGoodSet actualAmbientGapAdapted
    rfl
  have hτ0:τ 0=0:=by simp [τ,rankMeshTime]
  have hinit:a≤f 0∧f 0<K:=by unfold f;rw [hτ0];exact hb
  have hbound:=gridStop_endpoint_bound f a K (n+1) (2*L) (by omega) hinit hn
  dsimp only at hbound
  change (a:ℤ)-2*L≤(f j:ℤ)∧(f j:ℤ)≤(K:ℤ)+2*L at hbound
  have hpos:0<f j:=by omega
  have hGap:gapSequence η 0=f j:=rfl
  have hη:labTwoSided η:=hTwo _
  have hCl:centralGapClipped R η=(min R (f j):ℕ):=by rw [centralGapClipped_exact R η hη,hGap]
  have hCl0:0≤centralGapClipped R η:=by rw [hCl];positivity
  have hInd0:0≤anchorReadyIndicator Q η:=by unfold anchorReadyIndicator;by_cases h:η∈anchorReadySet Q <;> simp [h]
  rw [htime]
  change 1-anchorReadyIndicator Q η-centralGapClipped R η/(K:ℝ)-(τ j:ℝ)/(T:ℝ)≤0
  have hdiv0:0≤centralGapClipped R η/(K:ℝ):=div_nonneg hCl0 (by positivity)
  have htdiv0:0≤(τ j:ℝ)/(T:ℝ):=by positivity
  rcases gridStop_exitOrEnd good (n+1) () with H|H
  · change j=n+1 at H
    have e:τ j=T:=by rw [H];exact rankMeshTime_end 0 T (zero_le _) n
    rw [e,div_self (by exact_mod_cast hT.ne')]
    linarith
  · change ¬(a≤f j∧f j<K) at H
    by_cases hUpper:K≤f j
    · have hd:1≤centralGapClipped R η/(K:ℝ):=by rw [le_div_iff₀ (by positivity),one_mul,hCl];exact_mod_cast le_min hR hUpper
      linarith
    · have hLow:f j<a:=by omega
      have HR:η∈anchorReadySet Q:=anchorReady_of_positiveGap Q η hη (by rw [hGap];exact hpos) (by rw [hGap];omega)
      have e:anchorReadyIndicator Q η=1:=Set.indicator_of_mem HR _
      rw [e]
      linarith
#print axioms largeGapStop_readyDefectAE
end
end ASEP1D
