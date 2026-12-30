import ASEP1DLeftVacancyFrontStopReadyIntegral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem leftVacancyFrontStop_readyLower (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hm:(∑z∈S,p z*(z:ℝ))<0)
    (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (Q N K R:ℕ) (hQ:2*L<(Q:ℤ)) (hQR:Q≤R) (hNK:N<K) (hKR:K≤R)
    (T:NNReal) (hT:0<T)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) B)
    (hinit:∀ᵐω∂(pathLaw S ρ hρ hρ1 p hp).restrict B,solidNeighborhood Q (actualAmbientOrderEnvAdapted S 0 ω)∧vacancyFrontNat R (reflectConfig (actualAmbientOrderEnvAdapted S 0 ω))=N)
    (ε:ℝ) (hε:0<ε):
    ∀ᶠn:ℕ in atTop,
      (1-(N:ℝ)/K-(N:ℝ)/(-(∑z∈S,p z*(z:ℝ))*(T:ℝ)))*(pathLaw S ρ hρ hρ1 p hp).real B-
        ε*(1+1/(K:ℝ)+1/(-(∑z∈S,p z*(z:ℝ))*(T:ℝ)))≤
      ∫ω in B,anchorReadyIndicator Q (actualAmbientOrderEnvAdapted S (ambientMeshStopTime S (leftVacancyFrontGoodSet Q K R) T n ω) ω) ∂pathLaw S ρ hρ hρ1 p hp:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let m:=-(∑z∈S,p z*(z:ℝ))
  have hm0:0<m:=neg_pos.mpr hm
  let G:=leftVacancyFrontGoodSet Q K R
  let τ:=ambientMeshStopTime S G T
  let η:=fun n ω=>actualAmbientOrderEnvAdapted S (τ n ω) ω
  have hK:0<K:=by omega
  have hK0:0<(K:ℝ):=by exact_mod_cast hK
  have hT0:0<(T:ℝ):=by exact_mod_cast hT
  have hMT:0<m*(T:ℝ):=mul_pos hm0 hT0
  have hB':∀ᵐω∂μ.restrict B,actualAmbientOrderEnvAdapted S 0 ω∈G:=by
    filter_upwards [hinit] with ω hω
    exact ⟨hω.1,by rw [leftVacancyFrontClipped,vacancyFrontClipped_nat,hω.2];exact_mod_cast hNK⟩
  have hD:∀ξ,labTwoSided ξ→ξ∈G→ orderEnvGenerator S p (R:ℤ) L (leftVacancyFrontClipped R) ξ≤ -m:=by
    intro ξ hξ hG
    have E:=leftVacancyFront_generator S p hp hS R Q hQR ξ hG.1 L (by omega) hZ (by omega) (by
      have H:=hG.2
      rw [leftVacancyFrontClipped,vacancyFrontClipped_nat] at H
      have H':vacancyFrontNat R (reflectConfig ξ)<K:=by exact_mod_cast H
      omega)
    change _≤ -m
    simpa [m] using E
  have hE:=ambientCylinder_stoppedExpectation_bound S hS ρ hρ hρ1 p hp hpos (R:ℤ) L (by positivity) (by omega) hZ
    (leftVacancyFrontClipped R) (leftVacancyFrontClipped_support R) (leftVacancyFrontClipped_measurable R) R (leftVacancyFrontClipped_bound R)
    G (leftVacancyFrontGoodSet_measurable Q K R) (R:ℤ) (leftVacancyFrontGoodSet_support Q K R hQR) T m hm0.le hD B hB ε hε
  have hE2:=leftVacancyFrontStop_readyDefectIntegral S hS ρ hρ hρ1 p hp L hL hZ Q K R hQ hK T hT B hB' ε hε
  have hInit:(fun ω=>leftVacancyFrontClipped R (actualAmbientOrderEnvAdapted S 0 ω))=ᵐ[μ.restrict B] fun _=>(N:ℝ):=by
    filter_upwards [hinit] with ω hω
    rw [leftVacancyFrontClipped,vacancyFrontClipped_nat,hω.2]
  have hIB:(∫ω in B,leftVacancyFrontClipped R (actualAmbientOrderEnvAdapted S 0 ω)∂μ)= (N:ℝ)*μ.real B:=by
    rw [integral_congr_ae hInit,integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,mul_comm];rfl
  filter_upwards [hE,hE2] with n hA hC
  change (∫ω in B,leftVacancyFrontClipped R (η n ω) ∂μ)+m*(∫ω in B,(τ n ω:ℝ)∂μ)≤_ at hA
  rw [hIB] at hA
  have hF0:(0:ℝ)≤∫ω in B,leftVacancyFrontClipped R (η n ω)∂μ:=integral_nonneg (fun ω=>by rw [leftVacancyFrontClipped,vacancyFrontClipped_nat];positivity)
  have ht0:(0:ℝ)≤∫ω in B,(τ n ω:ℝ)∂μ:=integral_nonneg (fun ω=>by positivity)
  have hA1:(∫ω in B,leftVacancyFrontClipped R (η n ω)∂μ)≤(N:ℝ)*μ.real B+ε:=by linarith only [hA,mul_nonneg hm0.le ht0]
  have hA2:m*(∫ω in B,(τ n ω:ℝ)∂μ)≤(N:ℝ)*μ.real B+ε:=by linarith
  have hA1':(∫ω in B,leftVacancyFrontClipped R (η n ω)∂μ)/(K:ℝ)≤((N:ℝ)*μ.real B+ε)/(K:ℝ):=div_le_div_of_nonneg_right hA1 hK0.le
  have hA2':(∫ω in B,(τ n ω:ℝ)∂μ)/(T:ℝ)≤((N:ℝ)*μ.real B+ε)/(m*(T:ℝ)):=by
    rw [le_div_iff₀ hMT]
    calc
      _=m*(∫ω in B,(τ n ω:ℝ)∂μ):=by field_simp
      _≤_:=hA2
  change μ.real B-(∫ω in B,anchorReadyIndicator Q (η n ω)∂μ)-(∫ω in B,leftVacancyFrontClipped R (η n ω)∂μ)/(K:ℝ)-(∫ω in B,(τ n ω:ℝ)∂μ)/(T:ℝ)≤ε at hC
  change (1-(N:ℝ)/K-(N:ℝ)/(m*(T:ℝ)))*μ.real B-ε*(1+1/(K:ℝ)+1/(m*(T:ℝ)))≤∫ω in B,anchorReadyIndicator Q (η n ω)∂μ
  rw [add_div] at hA1' hA2'
  have e:(1-(N:ℝ)/K-(N:ℝ)/(m*(T:ℝ)))*μ.real B-ε*(1+1/(K:ℝ)+1/(m*(T:ℝ)))=
    μ.real B-((N:ℝ)*μ.real B/K+ε/K)-((N:ℝ)*μ.real B/(m*(T:ℝ))+ε/(m*(T:ℝ)))-ε:=by ring
  rw [e]
  linarith
#print axioms leftVacancyFrontStop_readyLower
end
end ASEP1D
