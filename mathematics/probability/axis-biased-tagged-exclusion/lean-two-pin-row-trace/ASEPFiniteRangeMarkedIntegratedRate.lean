import ASEPFiniteRangeMarkedNaturalHistoryEvaluation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedIntegratedRate (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (s d:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  ∫v in 0..(d:ℝ),asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))

theorem asepFiniteRangeMarkedIntegratedRateMeasurable (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (s d:NNReal):
    StronglyMeasurable (asepFiniteRangeMarkedIntegratedRate D p i s d):=by
  have hd:0≤(d:ℝ):=d.2
  unfold asepFiniteRangeMarkedIntegratedRate
  simp only [intervalIntegral.integral_of_le hd]
  exact StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc 0 (d:ℝ)))
    (asepFiniteRangeMarkedRateJointTimeMeasurable D p i s).stronglyMeasurable

theorem asepFiniteRangeMarkedRateTimeMeasurable (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (s:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    Measurable (fun v:ℝ=>asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))):=
  (asepFiniteRangeMarkedRateJointTimeMeasurable D p i s).comp (measurable_const.prodMk measurable_id)

theorem asepFiniteRangeMarkedRateIntervalIntegrable (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (s d:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    IntervalIntegrable (fun v:ℝ=>asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))) volume 0 d:=by
  have hd:0≤(d:ℝ):=d.2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd]
  exact Integrable.of_bound (asepFiniteRangeMarkedRateTimeMeasurable D p i s a).stronglyMeasurable.aestronglyMeasurable (p i)
    (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs,abs_of_nonneg (asepFiniteRangeMarkedRateBounds D p hp i _).1];exact (asepFiniteRangeMarkedRateBounds D p hp i _).2)

theorem asepFiniteRangeMarkedIntegratedRateBounds (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (s d:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    0≤asepFiniteRangeMarkedIntegratedRate D p i s d a∧asepFiniteRangeMarkedIntegratedRate D p i s d a≤(d:ℝ)*p i:=by
  constructor
  · exact intervalIntegral.integral_nonneg_of_forall d.2 (fun v=>(asepFiniteRangeMarkedRateBounds D p hp i _).1)
  · calc
      _≤∫v in 0..(d:ℝ),p i:=intervalIntegral.integral_mono_on d.2 (asepFiniteRangeMarkedRateIntervalIntegrable D p hp i s d a) intervalIntegrable_const (fun v _=>(asepFiniteRangeMarkedRateBounds D p hp i _).2)
      _=_:=by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem asepFiniteRangeMarkedIntegratedRateIntegrable (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D)) [IsFiniteMeasure μ]
    (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D}) (s d:NNReal):
    Integrable (asepFiniteRangeMarkedIntegratedRate D p i s d) μ:=Integrable.of_bound
  (asepFiniteRangeMarkedIntegratedRateMeasurable D p i s d).aestronglyMeasurable ((d:ℝ)*p i)
  (Eventually.of_forall fun a=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (asepFiniteRangeMarkedIntegratedRateBounds D p hp i s d a).1]
    exact (asepFiniteRangeMarkedIntegratedRateBounds D p hp i s d a).2)

def asepFiniteRangeMarkedCompensatedIncrement (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (s d:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  (asepFiniteRangeMarkedCountRegularization D a (s+d) i:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s i:ℝ)-
     asepFiniteRangeMarkedIntegratedRate D p i s d a

theorem asepFiniteRangeMarkedCompensatedIncrementIntegrable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(i:{z:Site // z∈D}) (s d:NNReal):
    Integrable (asepFiniteRangeMarkedCompensatedIncrement D p i s d) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  haveI:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  exact ((asepFiniteRangeMarkedCountIntegrable D ρ hρ hρ1 p hp i (s+d)).sub (asepFiniteRangeMarkedCountIntegrable D ρ hρ hρ1 p hp i s)).sub (asepFiniteRangeMarkedIntegratedRateIntegrable D _ p hp i s d)

#print axioms asepFiniteRangeMarkedIntegratedRateMeasurable
#print axioms asepFiniteRangeMarkedRateTimeMeasurable
#print axioms asepFiniteRangeMarkedRateIntervalIntegrable
#print axioms asepFiniteRangeMarkedIntegratedRateBounds
#print axioms asepFiniteRangeMarkedIntegratedRateIntegrable
#print axioms asepFiniteRangeMarkedCompensatedIncrementIntegrable
end
end ASEPTwoPin
