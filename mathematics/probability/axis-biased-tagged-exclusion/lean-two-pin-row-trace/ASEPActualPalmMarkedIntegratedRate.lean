import ASEPActualPalmMarkedNaturalHistoryEvaluation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedIntegratedRate (p:Fin 4→ℝ) (i:Fin 4) (s d:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  ∫v in 0..(d:ℝ),actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a (s+v.toNNReal))

theorem actualPalmMarkedIntegratedRateMeasurable (p:Fin 4→ℝ) (i:Fin 4) (s d:NNReal):
    StronglyMeasurable (actualPalmMarkedIntegratedRate p i s d):=by
  have hd:0≤(d:ℝ):=d.2
  unfold actualPalmMarkedIntegratedRate
  simp only [intervalIntegral.integral_of_le hd]
  exact StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc 0 (d:ℝ)))
    (actualPalmMarkedRateJointTimeMeasurable p i s).stronglyMeasurable

theorem actualPalmMarkedRateTimeMeasurable (p:Fin 4→ℝ) (i:Fin 4) (s:NNReal) (a:ActualPalmMarkedRealTimePath):
    Measurable (fun v:ℝ=>actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a (s+v.toNNReal))):=
  (actualPalmMarkedRateJointTimeMeasurable p i s).comp (measurable_const.prodMk measurable_id)

theorem actualPalmMarkedRateIntervalIntegrable (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (s d:NNReal) (a:ActualPalmMarkedRealTimePath):
    IntervalIntegrable (fun v:ℝ=>actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a (s+v.toNNReal))) volume 0 d:=by
  have hd:0≤(d:ℝ):=d.2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd]
  exact Integrable.of_bound (actualPalmMarkedRateTimeMeasurable p i s a).stronglyMeasurable.aestronglyMeasurable (p i)
    (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs,abs_of_nonneg (actualPalmMarkedRateBounds p hp i _).1];exact (actualPalmMarkedRateBounds p hp i _).2)

theorem actualPalmMarkedIntegratedRateBounds (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (s d:NNReal) (a:ActualPalmMarkedRealTimePath):
    0≤actualPalmMarkedIntegratedRate p i s d a∧actualPalmMarkedIntegratedRate p i s d a≤(d:ℝ)*p i:=by
  constructor
  · exact intervalIntegral.integral_nonneg_of_forall d.2 (fun v=>(actualPalmMarkedRateBounds p hp i _).1)
  · calc
      _≤∫v in 0..(d:ℝ),p i:=intervalIntegral.integral_mono_on d.2 (actualPalmMarkedRateIntervalIntegrable p hp i s d a) intervalIntegrable_const (fun v _=>(actualPalmMarkedRateBounds p hp i _).2)
      _=_:=by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem actualPalmMarkedIntegratedRateIntegrable (μ:Measure ActualPalmMarkedRealTimePath) [IsFiniteMeasure μ]
    (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (s d:NNReal):
    Integrable (actualPalmMarkedIntegratedRate p i s d) μ:=Integrable.of_bound
  (actualPalmMarkedIntegratedRateMeasurable p i s d).aestronglyMeasurable ((d:ℝ)*p i)
  (Eventually.of_forall fun a=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (actualPalmMarkedIntegratedRateBounds p hp i s d a).1]
    exact (actualPalmMarkedIntegratedRateBounds p hp i s d a).2)

def actualPalmMarkedCompensatedIncrement (p:Fin 4→ℝ) (i:Fin 4) (s d:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  (actualPalmMarkedCountRegularization a (s+d) i:ℝ)-(actualPalmMarkedCountRegularization a s i:ℝ)-
     actualPalmMarkedIntegratedRate p i s d a

theorem actualPalmMarkedCompensatedIncrementIntegrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (s d:NNReal):
    Integrable (actualPalmMarkedCompensatedIncrement p i s d) (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
  haveI:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  exact ((actualPalmMarkedCountIntegrable ρ hρ hρ1 p hp hpos i (s+d)).sub (actualPalmMarkedCountIntegrable ρ hρ hρ1 p hp hpos i s)).sub (actualPalmMarkedIntegratedRateIntegrable _ p hp i s d)

#print axioms actualPalmMarkedIntegratedRateMeasurable
#print axioms actualPalmMarkedRateTimeMeasurable
#print axioms actualPalmMarkedRateIntervalIntegrable
#print axioms actualPalmMarkedIntegratedRateBounds
#print axioms actualPalmMarkedIntegratedRateIntegrable
#print axioms actualPalmMarkedCompensatedIncrementIntegrable
end
end ASEPTwoPin
