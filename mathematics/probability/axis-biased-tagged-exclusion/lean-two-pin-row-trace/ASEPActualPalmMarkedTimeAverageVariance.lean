import ASEPActualPalmCovarianceCesaroIntegrated
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedEnvTimeIntegral (F:actualPalmCylinderSupClosure) (a:ActualPalmMarkedRealTimePath) (T:ℝ):ℝ:=
  ∫s in 0..T,actualPalmMarkedEnvRealObs F a s.toNNReal

theorem actualPalmMarkedEnvTimeIntegralSquare (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (F:actualPalmCylinderSupClosure) (hF:∀η,(F.1 η).im=0) (T:ℝ) (hT:0≤T):
    (∫a,(actualPalmMarkedEnvTimeIntegral F a T)^2 ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
      ∫s in 0..T,∫r in 0..T,actualPalmHilbertCovariance ρ hρ hρ1 p hp hpos
        (actualPalmSupClosureL2Map ρ hρ hρ1 F) |r-s|:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  haveI:IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) T)):=by
    constructor
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  unfold actualPalmMarkedEnvTimeIntegral
  simp_rw [intervalIntegral.integral_of_le hT]
  rw [actualPalmBoundedProcessVarianceFubini μ (volume.restrict (Ioc 0 T))
    (fun a t=>actualPalmMarkedEnvRealObs F a t.toNNReal)
    (actualPalmMarkedEnvRealObsJointMeasurable F) ‖F‖ (norm_nonneg _) (fun a t=>actualPalmMarkedEnvRealObsBound _ _ _)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  change (∫a,actualPalmMarkedEnvRealObs F a s.toNNReal*actualPalmMarkedEnvRealObs F a r.toNNReal ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=_

  rw [actualPalmMarkedEnvRealObsCovariance ρ hρ hρ1 p hp hpos F hF]
  rw [Real.coe_toNNReal _ hs.1.le,Real.coe_toNNReal _ hr.1.le]

theorem actualPalmMarkedCenteredEnvTimeAverageL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (F:actualPalmCylinderSupClosure) (hF:∀η,(F.1 η).im=0)
    (hc:actualPalmSupClosureL2Map ρ hρ hρ1 F ∅=0):
    Tendsto (fun T:ℝ=>T⁻¹^2*(∫a,(actualPalmMarkedEnvTimeIntegral F a T)^2
      ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)) atTop (𝓝 0):=by
  let f:=actualPalmSupClosureL2Map ρ hρ hρ1 F
  apply (actualPalmCesaroAbsLagDoubleIntegralZero
    (actualPalmHilbertCovariance ρ hρ hρ1 p hp hpos f)
    (actualPalmHilbertCovarianceContinuousOn ρ hρ hρ1 p hp hpos f)
    (‖f‖^2) (sq_nonneg _) (actualPalmHilbertCovarianceBound ρ hρ hρ1 p hp hpos f)
    (actualPalmHilbertCovarianceCesaro ρ hρ hρ1 p hp hpos f hc)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  rw [actualPalmMarkedEnvTimeIntegralSquare ρ hρ hρ1 p hp hpos F hF T hT]

#print axioms actualPalmMarkedEnvTimeIntegralSquare
#print axioms actualPalmMarkedCenteredEnvTimeAverageL2
end
end ASEPTwoPin
