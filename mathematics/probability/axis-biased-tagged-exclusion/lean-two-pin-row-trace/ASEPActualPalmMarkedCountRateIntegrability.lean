import ASEPActualPalmMarkedHistoryTruncCompensation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedCountRateSupBound (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (m:ℕ) (u:ActualPalmMarkedState):
    ((actualPalmMarkedCountRateSup p i m).1 u).re≤p i:=by
  rw [actualPalmMarkedCountRateSupApply]
  split_ifs <;> simp [hp]

theorem actualPalmMarkedCountTruncSupApply (i:Fin 4) (m:ℕ) (u:ActualPalmMarkedState):
    ((actualPalmMarkedCountTruncSup i m).1 u).re=(min (u.2 i) m:ℕ):=by
  change (actualPalmMarkedCountTrunc i m u.2).re=_
  simp [actualPalmMarkedCountTrunc]

theorem actualPalmMarkedCountRateTimeMeasurable (p:Fin 4→ℝ) (i:Fin 4) (m:ℕ) (a:ActualPalmMarkedRealTimePath) (s:NNReal):
    Measurable (fun v:ℝ=>((actualPalmMarkedCountRateSup p i m).1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re):=by
  have hT:Measurable (fun v:ℝ=>s+v.toNNReal):=measurable_const.add actualPalmMarkedRealTimeClampMeasurable
  have hP:Measurable (fun v:ℝ=>(a,s+v.toNNReal)):=measurable_const.prodMk hT
  exact Complex.continuous_re.measurable.comp ((actualPalmMarkedSupObservableMeasurable _).comp (actualPalmMarkedJointRegularizationJointMeasurable.comp hP))

theorem actualPalmMarkedCountRateIntervalIntegrable (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (m:ℕ)
    (a:ActualPalmMarkedRealTimePath) (s d:NNReal):
    IntervalIntegrable (fun v:ℝ=>((actualPalmMarkedCountRateSup p i m).1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re) volume 0 d:=by
  have hd:0≤(d:ℝ):=d.2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd]
  exact Integrable.of_bound (actualPalmMarkedCountRateTimeMeasurable p i m a s).stronglyMeasurable.aestronglyMeasurable (p i)
    (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs,abs_of_nonneg (actualPalmMarkedCountRateSupNonneg p hp i m _)];exact actualPalmMarkedCountRateSupBound p hp i m _)

theorem actualPalmMarkedCountRateIntegralBound (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4) (m:ℕ)
    (a:ActualPalmMarkedRealTimePath) (s d:NNReal):
    (∫v in 0..(d:ℝ),((actualPalmMarkedCountRateSup p i m).1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re)≤(d:ℝ)*p i:=by
  calc
    _≤∫v in 0..(d:ℝ),p i:=intervalIntegral.integral_mono_on d.2 (actualPalmMarkedCountRateIntervalIntegrable p hp i m a s d) (intervalIntegrable_const) (fun v _=>actualPalmMarkedCountRateSupBound p hp i m _)
    _=_:=by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

#print axioms actualPalmMarkedCountRateSupBound
#print axioms actualPalmMarkedCountTruncSupApply
#print axioms actualPalmMarkedCountRateTimeMeasurable
#print axioms actualPalmMarkedCountRateIntervalIntegrable
#print axioms actualPalmMarkedCountRateIntegralBound
end
end ASEPTwoPin
