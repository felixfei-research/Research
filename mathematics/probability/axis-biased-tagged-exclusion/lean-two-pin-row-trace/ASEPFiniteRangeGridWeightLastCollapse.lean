import ASEPFiniteRangeReflectedGridWeighted
import ASEPFiniteRangeEnvFiniteGridLaw
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 12000000

def asepFiniteRangeGridWeightedIntegral (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→ℝ) (hτ:Monotone τ) (f:Fin (n+1)→ActualPalmConfig→ℝ≥0∞):ℝ≥0∞:=
  ∫⁻a,∏i,f i (a i) ∂asepFiniteRangeEnvFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ

theorem asepFiniteRangeGridWeightedZero (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (τ:Fin 1→ℝ) (hτ:Monotone τ) (f:Fin 1→ActualPalmConfig→ℝ≥0∞) (hf:∀i,Measurable (f i)):
    asepFiniteRangeGridWeightedIntegral D ρ hρ hρ1 p hp 0 τ hτ f=∫⁻η,f 0 η ∂actualPalmBernoulliMeasure ρ hρ hρ1:=by
  unfold asepFiniteRangeGridWeightedIntegral asepFiniteRangeEnvFiniteGridLaw
  change (∫⁻a:Fin 1→ActualPalmConfig,∏i,f i (a i) ∂Measure.map (fun (η:ActualPalmConfig) (_:Fin 1)=>η) (actualPalmBernoulliMeasure ρ hρ hρ1))=_
  simp_rw [Fin.prod_univ_one]
  have hm:Measurable (fun a:Fin 1→ActualPalmConfig=>f 0 (a 0)):=(hf 0).comp (measurable_pi_apply 0)
  have hh:Measurable (fun (η:ActualPalmConfig) (_:Fin 1)=>η):=measurable_pi_lambda _ fun _=>measurable_id
  rw [lintegral_map hm hh]

theorem asepFiniteRangeGridWeightedLastCollapse (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+2)→ℝ) (hτ:Monotone τ)
    (f:Fin (n+2)→ActualPalmConfig→ℝ≥0∞) (hf:∀i,Measurable (f i)):
    asepFiniteRangeGridWeightedIntegral D ρ hρ hρ1 p hp (n+1) τ hτ f=
    asepFiniteRangeGridWeightedIntegral D ρ hρ hρ1 p hp n (Fin.init τ) (fun i j h=>hτ h)
      (fun i η=>f i.castSucc η*(if i=Fin.last n then asepFiniteRangeKernelWeight D ρ hρ hρ1 p hp
        (τ (Fin.last (n+1))-τ (Fin.last n).castSucc) (sub_nonneg.mpr (hτ (Fin.le_last _))) (f (Fin.last (n+1))) η else 1)):=by
  let ν:=asepFiniteRangeEnvFiniteGridLaw D ρ hρ hρ1 p hp n (Fin.init τ) (fun i j h=>hτ h)
  haveI:IsProbabilityMeasure ν:=asepFiniteRangeEnvFiniteGridProbability D ρ hρ hρ1 p hp n (Fin.init τ) (fun i j h=>hτ h)
  let d:=τ (Fin.last (n+1))-τ (Fin.last n).castSucc
  have hd:0≤d:=sub_nonneg.mpr (hτ (Fin.le_last _))
  let K:=asepFiniteRangeEnvironmentKernel D p hp d hd
  let K':Kernel (Fin (n+1)→ActualPalmConfig) ActualPalmConfig:=K.comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)
  let W:=fun a:Fin (n+2)→ActualPalmConfig=>∏i,f i (a i)
  have hW:Measurable W:=Finset.measurable_prod _ (fun i _=>(hf i).comp (measurable_pi_apply i))
  let S:=fun q:(Fin (n+1)→ActualPalmConfig)×ActualPalmConfig=>Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2
  have hS:Measurable S:=actualPalmFinSnocMeasurable (n+1)
  unfold asepFiniteRangeGridWeightedIntegral
  rw [asepFiniteRangeEnvFiniteGridLaw]
  change (∫⁻a,W a ∂Measure.map S (ν.compProd K'))=_
  rw [lintegral_map hW hS]
  have hWS:Measurable (fun q=>W (S q)):=hW.comp hS
  rw [Measure.lintegral_compProd hWS]
  change (∫⁻a,∫⁻b,W (S (a,b)) ∂K' a ∂ν)=∫⁻a,∏i:Fin (n+1),f i.castSucc (a i)*(if i=Fin.last n then asepFiniteRangeKernelWeight D ρ hρ hρ1 p hp d hd (f (Fin.last (n+1))) (a i) else 1) ∂ν
  apply lintegral_congr
  intro a
  have he:∀b,W (S (a,b))=(∏i:Fin (n+1),f i.castSucc (a i))*f (Fin.last (n+1)) b:=by
    intro b
    unfold W S
    rw [Fin.prod_univ_castSucc,Fin.snoc_last]
    simp_rw [Fin.snoc_castSucc]
  simp_rw [he,lintegral_const_mul _ (hf _)]
  change (∏i:Fin (n+1),f i.castSucc (a i))*
    asepFiniteRangeKernelWeight D ρ hρ hρ1 p hp d hd (f (Fin.last (n+1))) (a (Fin.last n))=_
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single (Fin.last n)]
  · simp
  · intro j _ hj; simp [hj]
  · simp

#print axioms asepFiniteRangeGridWeightedZero
#print axioms asepFiniteRangeGridWeightedLastCollapse
end
end ASEPTwoPin
