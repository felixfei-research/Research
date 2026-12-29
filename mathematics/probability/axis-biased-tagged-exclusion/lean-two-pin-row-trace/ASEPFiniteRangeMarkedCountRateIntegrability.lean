import ASEPFiniteRangeMarkedHistoryTruncCompensation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedCountRateSupBound (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (m:ℕ) (u:(ASEPFiniteRangeMarkedState D)):
    ((asepFiniteRangeMarkedCountRateSup D p i m).1 u).re≤p i:=by
  rw [asepFiniteRangeMarkedCountRateSupApply D]
  split_ifs <;> simp [hp]

theorem asepFiniteRangeMarkedCountTruncSupApply (D:Finset Site) (i:{z:Site // z∈D}) (m:ℕ) (u:(ASEPFiniteRangeMarkedState D)):
    ((asepFiniteRangeMarkedCountTruncSup D i m).1 u).re=(min (u.2 i) m:ℕ):=by
  change (asepFiniteRangeMarkedCountTrunc D i m u.2).re=_
  simp [asepFiniteRangeMarkedCountTrunc]

theorem asepFiniteRangeMarkedCountRateTimeMeasurable (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (m:ℕ) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (s:NNReal):
    Measurable (fun v:ℝ=>((asepFiniteRangeMarkedCountRateSup D p i m).1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re):=by
  have hT:Measurable (fun v:ℝ=>s+v.toNNReal):=measurable_const.add actualPalmMarkedRealTimeClampMeasurable
  have hP:Measurable (fun v:ℝ=>(a,s+v.toNNReal)):=measurable_const.prodMk hT
  exact Complex.continuous_re.measurable.comp ((asepFiniteRangeMarkedSupObservableMeasurable D _).comp ((asepFiniteRangeMarkedJointRegularizationJointMeasurable D).comp hP))

theorem asepFiniteRangeMarkedCountRateIntervalIntegrable (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (m:ℕ)
    (a:(ASEPFiniteRangeMarkedRealTimePath D)) (s d:NNReal):
    IntervalIntegrable (fun v:ℝ=>((asepFiniteRangeMarkedCountRateSup D p i m).1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re) volume 0 d:=by
  have hd:0≤(d:ℝ):=d.2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd]
  exact Integrable.of_bound (asepFiniteRangeMarkedCountRateTimeMeasurable D p i m a s).stronglyMeasurable.aestronglyMeasurable (p i)
    (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs,abs_of_nonneg (asepFiniteRangeMarkedCountRateSupNonneg D p hp i m _)];exact asepFiniteRangeMarkedCountRateSupBound D p hp i m _)

theorem asepFiniteRangeMarkedCountRateIntegralBound (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (m:ℕ)
    (a:(ASEPFiniteRangeMarkedRealTimePath D)) (s d:NNReal):
    (∫v in 0..(d:ℝ),((asepFiniteRangeMarkedCountRateSup D p i m).1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re)≤(d:ℝ)*p i:=by
  calc
    _≤∫v in 0..(d:ℝ),p i:=intervalIntegral.integral_mono_on d.2 (asepFiniteRangeMarkedCountRateIntervalIntegrable D p hp i m a s d) (intervalIntegrable_const) (fun v _=>asepFiniteRangeMarkedCountRateSupBound D p hp i m _)
    _=_:=by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

#print axioms asepFiniteRangeMarkedCountRateSupBound
#print axioms asepFiniteRangeMarkedCountTruncSupApply
#print axioms asepFiniteRangeMarkedCountRateTimeMeasurable
#print axioms asepFiniteRangeMarkedCountRateIntervalIntegrable
#print axioms asepFiniteRangeMarkedCountRateIntegralBound
end
end ASEPTwoPin
