import ASEP1DLeftVacancyFrontGoodSet
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem leftVacancyFrontStop_readyDefectAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (Q K R:ℕ) (hQ:2*L<(Q:ℤ)) (hK:0<K) (T:NNReal) (hT:0<T)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:∀ᵐω∂(pathLaw S ρ hρ hρ1 p hp).restrict B,actualAmbientOrderEnvAdapted S 0 ω∈leftVacancyFrontGoodSet Q K R):
    ∀ᵐω∂(pathLaw S ρ hρ hρ1 p hp).restrict B,∀ᶠn:ℕ in atTop,
      1-anchorReadyIndicator Q (actualAmbientOrderEnvAdapted S (ambientMeshStopTime S (leftVacancyFrontGoodSet Q K R) T n ω) ω)-
        leftVacancyFrontClipped R (actualAmbientOrderEnvAdapted S (ambientMeshStopTime S (leftVacancyFrontGoodSet Q K R) T n ω) ω)/(K:ℝ)-
        (ambientMeshStopTime S (leftVacancyFrontGoodSet Q K R) T n ω:ℝ)/(T:ℝ)≤0:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  filter_upwards [hB,ae_restrict_of_ae (actualGap_meshJumpBound_eventuallyAE S hS ρ hρ hρ1 p hp L (by omega) hZ T),
    ae_restrict_of_ae (actualAmbientOrderEnv_twoSidedAE S hS ρ hρ hρ1 p hp)] with ω hb hd hTwo
  filter_upwards [hd] with n hn
  let τ:=rankMeshTime 0 (rankMeshWidth 0 T n)
  let η:=fun i=>actualAmbientOrderEnvAdapted S (τ i) ω
  let good:=fun i (_:Unit)=>η i∈leftVacancyFrontGoodSet Q K R
  let j:=gridStop good (n+1) ()
  have htime:ambientMeshStopTime S (leftVacancyFrontGoodSet Q K R) T n ω=τ j:=rfl
  have hτ0:τ 0=0:=by simp [τ,rankMeshTime]
  have hinit:good 0 ():=by unfold good η;rw [hτ0];exact hb
  have hj:j≤n+1:=gridStop_le good (n+1) ()
  have hj0:0<j:=(gridStop_alive_iff good (n+1) 0 () (by omega)).mpr fun i hi=>by
    have E:i=0:=by omega
    rw [E]
    exact hinit
  have hPrev:good (j-1) ():=(gridStop_alive_iff good (n+1) (j-1) () (by omega)).mp (by omega) _ le_rfl
  have hPrevSolid:solidNeighborhood Q (η (j-1)):=hPrev.1
  have hPrevGap:gapSequence (η (j-1)) 0=0:=solidNeighborhood_gapZero Q (by omega) _ (hTwo _) hPrevSolid
  have hStep:=hn (j-1) (by omega)
  change |(gapSequence (η ((j-1)+1)) 0:ℤ)-(gapSequence (η (j-1)) 0:ℤ)|≤2*L at hStep
  rw [show j-1+1=j by omega,hPrevGap] at hStep
  have hGap:gapSequence (η j) 0<Q:=by rw [abs_le] at hStep;omega
  have hInd0:0≤anchorReadyIndicator Q (η j):=by unfold anchorReadyIndicator;by_cases h:η j∈anchorReadySet Q <;> simp [h]
  have hF0:0≤leftVacancyFrontClipped R (η j):=by rw [leftVacancyFrontClipped,vacancyFrontClipped_nat];positivity
  rw [htime]
  change 1-anchorReadyIndicator Q (η j)-leftVacancyFrontClipped R (η j)/(K:ℝ)-(τ j:ℝ)/(T:ℝ)≤0
  have hdiv0:0≤leftVacancyFrontClipped R (η j)/(K:ℝ):=div_nonneg hF0 (by positivity)
  have ht0:0≤(τ j:ℝ)/(T:ℝ):=by positivity
  rcases gridStop_exitOrEnd good (n+1) () with H|H
  · change j=n+1 at H
    have e:τ j=T:=by rw [H];exact rankMeshTime_end 0 T (zero_le _) n
    rw [e,div_self (by exact_mod_cast hT.ne')]
    linarith
  · change ¬(solidNeighborhood Q (η j)∧leftVacancyFrontClipped R (η j)<(K:ℝ)) at H
    by_cases hUpper:(K:ℝ)≤leftVacancyFrontClipped R (η j)
    · have E:1≤leftVacancyFrontClipped R (η j)/(K:ℝ):=by rw [le_div_iff₀ (by positivity),one_mul];exact hUpper
      linarith
    · have hNS:¬solidNeighborhood Q (η j):=fun h=>H ⟨h,lt_of_not_ge hUpper⟩
      have HR:=anchorReady_of_notSolid Q (η j) (hTwo _) hGap hNS
      rw [show anchorReadyIndicator Q (η j)=1 from Set.indicator_of_mem HR _]
      linarith
#print axioms leftVacancyFrontStop_readyDefectAE
end
end ASEP1D
