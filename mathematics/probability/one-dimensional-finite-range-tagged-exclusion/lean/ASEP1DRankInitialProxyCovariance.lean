import ASEP1DRankInitialOrthogonality
import ASEP1DRankInitialProxyMartingaleData
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem genericLinearEnergyCovariance {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (N:NNReal→Ω→ℝ) (hN:∀t,MemLp (N t) 2 μ) (σ:ℝ)
    (hE:∀t,∫ω,(N t ω)^2∂μ=(t:ℝ)*σ)
    (hD:∀s t:NNReal,s≤t→∫ω,(N t ω-N s ω)^2∂μ=((t:ℝ)-(s:ℝ))*σ) (s t:NNReal):
    (∫ω,N s ω*N t ω∂μ)=(min s t:NNReal).toReal*σ:=by
  have hC(s t:NNReal)(hst:s≤t):(∫ω,N s ω*N t ω∂μ)=(s:ℝ)*σ:=by
    have hs:= (memLp_two_iff_integrable_sq (hN s).aestronglyMeasurable).mp (hN s)
    have ht:= (memLp_two_iff_integrable_sq (hN t).aestronglyMeasurable).mp (hN t)
    have hstI:=(hN s).integrable_mul (hN t)
    have H: (∫ω,(N t ω-N s ω)^2∂μ)= (∫ω,(N t ω)^2∂μ)+(∫ω,(N s ω)^2∂μ)-2*(∫ω,N s ω*N t ω∂μ):=by
      have he:(fun ω=>(N t ω-N s ω)^2)=(fun ω=>N t ω^2+N s ω^2-2*(N s ω*N t ω)):=by ext ω;ring
      rw [he]
      have J:=integral_sub (ht.add hs) (hstI.const_mul 2)
      simp only [Pi.add_apply,Pi.mul_apply] at J
      rw [J,integral_add ht hs,integral_const_mul]
    rw [hD _ _ hst,hE,hE] at H
    linarith
  rcases le_total s t with h|h
  · rw [min_eq_left h];exact hC _ _ h
  · rw [min_eq_right h];simp_rw [mul_comm (N s _)];exact hC _ _ h
theorem rankInitialMartingaleProxy_covariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S)
    (N:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ) (σ:ℝ)
    (hN:asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) (pathLaw S ρ hρ hρ1 p hp) N)
    (hNL:∀t,MemLp (N t) 2 (pathLaw S ρ hρ hρ1 p hp))
    (hN0:∀ᵐω∂pathLaw S ρ hρ hρ1 p hp,N 0 ω=0)
    (hE:∀t,∫ω,(N t ω)^2∂pathLaw S ρ hρ hρ1 p hp=(t:ℝ)*σ)
    (hD:∀s t:NNReal,s≤t→∫ω,(N t ω-N s ω)^2∂pathLaw S ρ hρ hρ1 p hp=((t:ℝ)-(s:ℝ))*σ)
    (a:ℝ) (s t:NNReal):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let G:=fun t ω=>N t ω+initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t)
    (∫ω,G s ω*G t ω∂μ)=((min s t:NNReal):ℝ)*σ+ρ*(1-ρ)*(initialRayClock a (min s t):ℝ):=by
  intro μ G
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let I:=fun t ω=>initialRaySum ρ (envAt S ω 0) (decide (0≤a)) (initialRayClock a t)
  have hI(t:NNReal):MemLp (I t) 2 μ:=(actualInitialRay_memLpFourth S hS ρ hρ hρ1 p hp a t).1.mono_exponent (by norm_num)
  have h1:Integrable (fun ω=>N s ω*N t ω) μ:=(hNL s).integrable_mul (hNL t)
  have h2:Integrable (fun ω=>N s ω*I t ω) μ:=(hNL s).integrable_mul (hI t)
  have h3:Integrable (fun ω=>I s ω*N t ω) μ:=(hI s).integrable_mul (hNL t)
  have h4:Integrable (fun ω=>I s ω*I t ω) μ:=(hI s).integrable_mul (hI t)
  have hC1:=genericLinearEnergyCovariance μ N hNL σ hE hD s t
  have hC2:=rankMartingale_initialRay_orthogonal ρ hρ hρ1 S p hp N hN hN0 a s t
  have hC3:=rankMartingale_initialRay_orthogonal ρ hρ hρ1 S p hp N hN hN0 a t s
  have hC4:=actualInitialRay_covariance S hS ρ hρ hρ1 p hp a s t
  calc
    _=∫ω,N s ω*N t ω+N s ω*I t ω+I s ω*N t ω+I s ω*I t ω∂μ:=by apply integral_congr_ae;exact Eventually.of_forall fun ω=>by unfold G I;ring
    _=(∫ω,N s ω*N t ω∂μ)+(∫ω,N s ω*I t ω∂μ)+(∫ω,I s ω*N t ω∂μ)+(∫ω,I s ω*I t ω∂μ):=by
      have J:=integral_add ((h1.add h2).add h3) h4
      have K:=integral_add (h1.add h2) h3
      simp only [Pi.add_apply] at J K
      rw [J,K,integral_add h1 h2]
    _=_:=by
      change (∫ω,N s ω*N t ω∂μ)+(∫ω,N s ω*I t ω∂μ)+(∫ω,I s ω*N t ω∂μ)+(∫ω,I s ω*I t ω∂μ)=_
      rw [hC1]
      change (∫ω,N s ω*I t ω∂μ)=0 at hC2
      change (∫ω,N t ω*I s ω∂μ)=0 at hC3
      change (∫ω,I s ω*I t ω∂μ)=_ at hC4
      simp_rw [mul_comm (I s _) (N t _)]
      rw [hC2,hC3,hC4];ring
#print axioms genericLinearEnergyCovariance
#print axioms rankInitialMartingaleProxy_covariance
end
end ASEP1D
