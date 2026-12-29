import ASEPActualPalmReversedIntervalIntegralExact
import ASEPActualPalmMarkedEnvironmentMartingaleExactEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

def actualPalmIntervalDynkin (F G:actualPalmCylinderSupClosure) (r s:NNReal) (hs:s≤r) (b:ActualPalmIntervalPath r):ℝ:=
  (F.1 (actualPalmIntervalEval r s hs b)).re-(F.1 (actualPalmIntervalEval r 0 (zero_le _) b)).re-
    actualPalmIntervalObservableIntegral G r s b

theorem actualPalmIntervalDynkinMeasurable (F G:actualPalmCylinderSupClosure) (r s:NNReal) (hs:s≤r):
    Measurable (actualPalmIntervalDynkin F G r s hs):=by
  have hm:∀t:NNReal,∀ht:t≤r,Measurable (fun b:ActualPalmIntervalPath r=>(F.1 (actualPalmIntervalEval r t ht b)).re):=
    fun t ht=>Complex.continuous_re.measurable.comp ((actualPalmSupObservableMeasurable F).comp (actualPalmIntervalEvalMeasurable _ _ _))
  exact ((hm s hs).sub (hm 0 (zero_le _))).sub (actualPalmIntervalObservableIntegralMeasurable G r s)

def actualPalmBackwardEnvDynkin (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (r s:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  let G:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmCylinderSupport V)
    (actualPalmCylinderGenerator ρ (actualPalmReflectRate p) V g)
  actualPalmMarkedEnvRealObs F a (r-s)-actualPalmMarkedEnvRealObs F a r-
    ∫v in ((r:ℝ)-(s:ℝ))..(r:ℝ),actualPalmMarkedEnvRealObs G a v.toNNReal

theorem actualPalmIntervalDynkinForwardAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (r s:NNReal) (hs:s≤r):
    let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
    let G:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      actualPalmIntervalDynkin F G r s hs (actualPalmMarkedEnvIntervalPath r a)=actualPalmMarkedEnvMartingale ρ p V g s a:=by
  dsimp only
  filter_upwards [actualPalmActualIntervalObservableIntegralExactAE ρ hρ hρ1 p hp hpos (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g) r s hs,
    actualPalmMarkedAdaptedEnvCylinderIntegralExactAllAE ρ hρ hρ1 p hp hpos (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)] with a h1 h2
  unfold actualPalmIntervalDynkin actualPalmMarkedEnvMartingale
  dsimp only
  rw [h1,h2 s,actualPalmMarkedEnvCylinderEval,actualPalmMarkedEnvCylinderEval]
  congr 1
  unfold actualPalmMarkedSupIntegrated actualPalmMarkedEnvRealObs
  simp only [zero_add]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  rw [actualPalmMarkedEnvCylinderEval]
  rfl

theorem actualPalmIntervalDynkinBackwardAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (r s:NNReal) (hs:s≤r):
    let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
    let G:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmCylinderSupport V)
      (actualPalmCylinderGenerator ρ (actualPalmReflectRate p) V g)
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      actualPalmIntervalDynkin F G r s hs (actualPalmMarkedEnvReversedIntervalPath r a)=actualPalmBackwardEnvDynkin ρ p V g r s a:=by
  dsimp only
  filter_upwards [actualPalmReversedIntervalObservableIntegralExactAE ρ hρ hρ1 p hp hpos (actualPalmCylinderSupport V)
    (actualPalmCylinderGenerator ρ (actualPalmReflectRate p) V g) r s hs] with a h
  unfold actualPalmIntervalDynkin actualPalmBackwardEnvDynkin
  rw [h]
  unfold actualPalmIntervalEval actualPalmMarkedEnvReversedIntervalPath actualPalmMarkedEnvRealObs
  simp only [tsub_zero]

theorem actualPalmBackwardDynkinCountableLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (r:NNReal) (times:ℕ→NNReal) (ht:∀n,times n≤r):
    Measure.map (fun a:ActualPalmMarkedRealTimePath=>fun n=>actualPalmBackwardEnvDynkin ρ p V g r (times n) a)
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
    Measure.map (fun a:ActualPalmMarkedRealTimePath=>fun n=>actualPalmMarkedEnvMartingale ρ (actualPalmReflectRate p) V g (times n) a)
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp)):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let ν:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp)
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  let G:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmCylinderSupport V)
    (actualPalmCylinderGenerator ρ (actualPalmReflectRate p) V g)
  let H:=fun b:ActualPalmIntervalPath r=>fun n=>actualPalmIntervalDynkin F G r (times n) (ht n) b
  have hH:Measurable H:=measurable_pi_lambda _ fun n=>actualPalmIntervalDynkinMeasurable F G r _ _
  have HA:Measure.map (fun a:ActualPalmMarkedRealTimePath=>fun n=>actualPalmBackwardEnvDynkin ρ p V g r (times n) a) μ=
      Measure.map (H∘actualPalmMarkedEnvReversedIntervalPath r) μ:=by
    apply Measure.map_congr
    have HA':∀ᵐa ∂μ,∀n:ℕ,H (actualPalmMarkedEnvReversedIntervalPath r a) n=actualPalmBackwardEnvDynkin ρ p V g r (times n) a:=by
      rw [ae_all_iff]
      exact fun n=>actualPalmIntervalDynkinBackwardAE ρ hρ hρ1 p hp hpos V g r (times n) (ht n)
    filter_upwards [HA'] with a ha
    funext n
    exact (ha n).symm
  have HB:Measure.map (fun a:ActualPalmMarkedRealTimePath=>fun n=>actualPalmMarkedEnvMartingale ρ (actualPalmReflectRate p) V g (times n) a) ν=
      Measure.map (H∘actualPalmMarkedEnvIntervalPath r) ν:=by
    apply Measure.map_congr
    have HB':∀ᵐa ∂ν,∀n:ℕ,H (actualPalmMarkedEnvIntervalPath r a) n=actualPalmMarkedEnvMartingale ρ (actualPalmReflectRate p) V g (times n) a:=by
      rw [ae_all_iff]
      exact fun n=>actualPalmIntervalDynkinForwardAE ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp)
        (actualPalmReflectRatePositiveSum p hp hpos) V g r (times n) (ht n)
    filter_upwards [HB'] with a ha
    funext n
    exact (ha n).symm
  rw [HA,HB,←Measure.map_map hH (actualPalmMarkedEnvReversedIntervalPathMeasurable r),
    ←Measure.map_map hH (actualPalmMarkedEnvIntervalPathMeasurable r),actualPalmMarkedEnvIntervalTimeReversal ρ hρ hρ1 p hp hpos r]

#print axioms actualPalmIntervalDynkinMeasurable
#print axioms actualPalmIntervalDynkinForwardAE
#print axioms actualPalmIntervalDynkinBackwardAE
#print axioms actualPalmBackwardDynkinCountableLaw
end
end ASEPTwoPin
