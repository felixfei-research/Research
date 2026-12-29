import ASEPFiniteRangeMarkedRealTimeCoordinateChangeBound
import ASEPActualPalmMarkedEnvironmentRegularity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedClampedEnv (D:Finset Site) (a:ASEPFiniteRangeMarkedRealTimePath D):ActualPalmRealTimePath:=
  fun k=>(asepFiniteRangeMarkedPathState D a k.1.toNNReal).1 k.2

theorem asepFiniteRangeMarkedClampedEnvMeasurable (D:Finset Site):
    Measurable (asepFiniteRangeMarkedClampedEnv D):=
  measurable_pi_lambda _ fun k=>(measurable_pi_apply k.2).comp (measurable_fst.comp (asepFiniteRangeMarkedPathStateMeasurable D k.1.toNNReal))

theorem asepFiniteRangeMarkedRealTimeFlipIntegral (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (x:Site) (s t:ℝ):
    (∫⁻a,actualBoolFlip (asepFiniteRangeMarkedClampedEnv D a (s,x)) (asepFiniteRangeMarkedClampedEnv D a (t,x)) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp {a|(asepFiniteRangeMarkedPathState D a s.toNNReal).1 x≠(asepFiniteRangeMarkedPathState D a t.toNNReal).1 x}:=by
  let A:Set (ASEPFiniteRangeMarkedRealTimePath D):={a|(asepFiniteRangeMarkedPathState D a s.toNNReal).1 x≠(asepFiniteRangeMarkedPathState D a t.toNNReal).1 x}
  have hs:Measurable (fun a=>asepFiniteRangeMarkedClampedEnv D a (s,x)):=(measurable_pi_apply (s,x) : Measurable (fun b:ActualPalmRealTimePath=>b (s,x))).comp (asepFiniteRangeMarkedClampedEnvMeasurable D)
  have ht:Measurable (fun a=>asepFiniteRangeMarkedClampedEnv D a (t,x)):=(measurable_pi_apply (t,x) : Measurable (fun b:ActualPalmRealTimePath=>b (t,x))).comp (asepFiniteRangeMarkedClampedEnvMeasurable D)
  have hm:MeasurableSet A:=actualMeasurableBoolNe _ _ hs ht
  have he:(fun a=>actualBoolFlip (asepFiniteRangeMarkedClampedEnv D a (s,x)) (asepFiniteRangeMarkedClampedEnv D a (t,x)))=A.indicator (fun _=>1):=by
    funext a
    by_cases h:(asepFiniteRangeMarkedPathState D a s.toNNReal).1 x=(asepFiniteRangeMarkedPathState D a t.toNNReal).1 x
    · simp [actualBoolFlip,A,asepFiniteRangeMarkedClampedEnv,h]
    · simp [actualBoolFlip,A,asepFiniteRangeMarkedClampedEnv,h]
  rw [he,lintegral_indicator hm]
  simp [A]

theorem asepFiniteRangeMarkedClampedFlipBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (x:Site) (s t:ℝ) (hst:s≤t):
    (∫⁻a,actualBoolFlip (asepFiniteRangeMarkedClampedEnv D a (s,x)) (asepFiniteRangeMarkedClampedEnv D a (t,x)) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤
      ENNReal.ofReal ((32*(∑i∈D,p i))*(t-s)):=by
  rw [asepFiniteRangeMarkedRealTimeFlipIntegral]
  apply (asepFiniteRangeMarkedRealTimeCoordinateChangeBound D ρ hρ hρ1 p hp x s.toNNReal t.toNNReal (Real.toNNReal_mono hst)).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i))
  by_cases h:0≤s
  · rw [Real.coe_toNNReal _ h,Real.coe_toNNReal _ (h.trans hst)]
  · rw [Real.toNNReal_of_nonpos (le_of_not_ge h)]
    by_cases h':0≤t
    · rw [Real.coe_toNNReal _ h'];simp;linarith
    · rw [Real.toNNReal_of_nonpos (le_of_not_ge h')];simp;linarith

theorem asepFiniteRangeMarkedClampedVariationBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (x:Site) (n:ℕ) (τ:Fin (n+1)→ℝ) (hτ:Monotone τ):
    (∫⁻a,actualBoolFiniteVariation n (fun i=>asepFiniteRangeMarkedClampedEnv D a (τ i,x)) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤
      ENNReal.ofReal ((32*(∑i∈D,p i))*(τ (Fin.last n)-τ 0)):=by
  let C:=32*(∑i∈D,p i)
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  induction n with
  | zero=>simp [actualBoolFiniteVariation]
  | succ n ih=>
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let s:=τ (Fin.last n).castSucc
    let t:=τ (Fin.last (n+1))
    let r:=τ 0
    have hrs:r≤s:=hτ (Fin.zero_le _)
    have hst:s≤t:=hτ (Fin.le_last _)
    have hτ0:Monotone (Fin.init τ):=fun i j hij=>hτ hij
    have hih:=ih (Fin.init τ) hτ0
    change (∫⁻a,actualBoolFiniteVariation n (fun i=>asepFiniteRangeMarkedClampedEnv D a (τ i.castSucc,x)) ∂μ)≤ENNReal.ofReal (C*(s-r)) at hih
    have hm:Measurable (fun a:ASEPFiniteRangeMarkedRealTimePath D=>actualBoolFiniteVariation n (fun i=>asepFiniteRangeMarkedClampedEnv D a (τ i.castSucc,x))) :=
      (actualBoolFiniteVariationMeasurable n _ (fun i=>measurable_pi_apply (τ i.castSucc,x))).comp (asepFiniteRangeMarkedClampedEnvMeasurable D)
    change (∫⁻a,actualBoolFiniteVariation n (fun i=>asepFiniteRangeMarkedClampedEnv D a (τ i.castSucc,x))+actualBoolFlip (asepFiniteRangeMarkedClampedEnv D a (s,x)) (asepFiniteRangeMarkedClampedEnv D a (t,x)) ∂μ)≤ENNReal.ofReal (C*(t-r))
    rw [lintegral_add_left hm]
    calc
      _≤ENNReal.ofReal (C*(s-r))+ENNReal.ofReal (C*(t-s)):=add_le_add hih (asepFiniteRangeMarkedClampedFlipBound D ρ hρ hρ1 p hp x s t hst)
      _=ENNReal.ofReal (C*(t-r)):=by
        rw [←ENNReal.ofReal_add (mul_nonneg hC (sub_nonneg.mpr hrs)) (mul_nonneg hC (sub_nonneg.mpr hst))]
        congr 1;ring

#print axioms asepFiniteRangeMarkedClampedEnvMeasurable
#print axioms asepFiniteRangeMarkedRealTimeFlipIntegral
#print axioms asepFiniteRangeMarkedClampedFlipBound
#print axioms asepFiniteRangeMarkedClampedVariationBound
end
end ASEPTwoPin
