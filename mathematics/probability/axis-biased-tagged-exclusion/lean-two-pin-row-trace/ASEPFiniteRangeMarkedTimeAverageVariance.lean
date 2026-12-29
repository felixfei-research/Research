import ASEPActualPalmCovarianceCesaroIntegrated
import ASEPFiniteRangeMarkedStationaryCovarianceCesaro
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedEnvTimeIntegral (D:Finset Site) (F:actualPalmCylinderSupClosure) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (T:ℝ):ℝ:=
  ∫s in 0..T,asepFiniteRangeMarkedEnvRealObs D F a s.toNNReal

theorem asepFiniteRangeMarkedEnvTimeIntegralSquare (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (F:actualPalmCylinderSupClosure) (hF:∀η,(F.1 η).im=0) (T:ℝ) (hT:0≤T):
    (∫a,(asepFiniteRangeMarkedEnvTimeIntegral D F a T)^2 ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      ∫s in 0..T,∫r in 0..T,asepFiniteRangeHilbertCovariance ρ hρ hρ1 D hD p hp hpos
        (actualPalmSupClosureL2Map ρ hρ hρ1 F) |r-s|:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  haveI:IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) T)):=by
    constructor
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  unfold asepFiniteRangeMarkedEnvTimeIntegral
  simp_rw [intervalIntegral.integral_of_le hT]
  rw [actualPalmBoundedProcessVarianceFubini μ (volume.restrict (Ioc 0 T))
    (fun a t=>asepFiniteRangeMarkedEnvRealObs D F a t.toNNReal)
    (asepFiniteRangeMarkedEnvRealObsJointMeasurable D F) ‖F‖ (norm_nonneg _) (fun a t=>asepFiniteRangeMarkedEnvRealObsBound D _ _ _)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  change (∫a,asepFiniteRangeMarkedEnvRealObs D F a s.toNNReal*asepFiniteRangeMarkedEnvRealObs D F a r.toNNReal ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=_

  rw [asepFiniteRangeMarkedEnvRealObsCovariance ρ hρ hρ1 D hD p hp hpos F hF]
  rw [Real.coe_toNNReal _ hs.1.le,Real.coe_toNNReal _ hr.1.le]

theorem asepFiniteRangeMarkedCenteredEnvTimeAverageL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (F:actualPalmCylinderSupClosure) (hF:∀η,(F.1 η).im=0)
    (hc:actualPalmSupClosureL2Map ρ hρ hρ1 F ∅=0):
    Tendsto (fun T:ℝ=>T⁻¹^2*(∫a,(asepFiniteRangeMarkedEnvTimeIntegral D F a T)^2
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)) atTop (𝓝 0):=by
  let f:=actualPalmSupClosureL2Map ρ hρ hρ1 F
  apply (actualPalmCesaroAbsLagDoubleIntegralZero
    (asepFiniteRangeHilbertCovariance ρ hρ hρ1 D hD p hp hpos f)
    (asepFiniteRangeHilbertCovarianceContinuousOn ρ hρ hρ1 D hD p hp hpos f)
    (‖f‖^2) (sq_nonneg _) (asepFiniteRangeHilbertCovarianceBound ρ hρ hρ1 D hD p hp hpos f)
    (asepFiniteRangeHilbertCovarianceCesaro ρ hρ hρ1 D hD p hp hpos f hc)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  rw [asepFiniteRangeMarkedEnvTimeIntegralSquare ρ hρ hρ1 D hD p hp hpos F hF T hT]

#print axioms asepFiniteRangeMarkedEnvTimeIntegralSquare
#print axioms asepFiniteRangeMarkedCenteredEnvTimeAverageL2
end
end ASEPTwoPin
