import ASEPActualPalmFinitePathVariation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmRealTimeVariationBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (x:Site):
    ∃C:ℝ,0≤C∧∀n:ℕ,∀τ:Fin (n+1)→ℝ,Monotone τ→
      (∫⁻a,actualBoolFiniteVariation n (fun i=>a (τ i,x)) ∂actualPalmRealTimeMeasure ρ hρ hρ1 p hp)≤
        ENNReal.ofReal (C*(τ (Fin.last n)-τ 0)):=by
  obtain ⟨C,hC,H⟩:=actualPalmRealTimeFlipBoundAll ρ hρ hρ1 p hp hpos x
  refine ⟨C,hC,?_⟩
  intro n
  induction n with
  | zero=>intro τ hτ;simp [actualBoolFiniteVariation]
  | succ n ih=>
    intro τ hτ
    let μ:=actualPalmRealTimeMeasure ρ hρ hρ1 p hp
    let s:=τ (Fin.last n).castSucc
    let t:=τ (Fin.last (n+1))
    let r:=τ 0
    have hrs:r≤s:=hτ (Fin.zero_le _)
    have hst:s≤t:=hτ (Fin.le_last _)
    have hτ0:Monotone (Fin.init τ):=fun i j hij=>hτ hij
    have hih:=ih (Fin.init τ) hτ0
    change (∫⁻a,actualBoolFiniteVariation n (fun i=>a (τ i.castSucc,x)) ∂μ)≤ENNReal.ofReal (C*(s-r)) at hih
    have hm:Measurable (fun a:ActualPalmRealTimePath=>actualBoolFiniteVariation n (fun i=>a (τ i.castSucc,x))) :=
      actualBoolFiniteVariationMeasurable n _ (fun i=>measurable_pi_apply _)
    change (∫⁻a,actualBoolFiniteVariation n (fun i=>a (τ i.castSucc,x))+actualBoolFlip (a (s,x)) (a (t,x)) ∂μ)≤ENNReal.ofReal (C*(t-r))
    rw [lintegral_add_left hm,actualPalmRealTimeFlipIntegral]
    calc
      _≤ENNReal.ofReal (C*(s-r))+ENNReal.ofReal (C*(t-s)):=add_le_add hih (H s t hst)
      _=ENNReal.ofReal (C*(t-r)):=by
        rw [←ENNReal.ofReal_add (mul_nonneg hC (sub_nonneg.mpr hrs)) (mul_nonneg hC (sub_nonneg.mpr hst))]
        congr 1;ring

#print axioms actualPalmRealTimeVariationBound
end
end ASEPTwoPin
