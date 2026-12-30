import ASEP1DRelativeBulkRateTimeMeasurable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem actualRelativeBulkRateTime_intervalIntegrable (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal):
    IntervalIntegrable (fun v:ℝ=>actualRelativeBulkRateAt S p b w a v.toNNReal) volume (s:ℝ) (t:ℝ):=by
  have hm0:=actualRelativeBulkRateTimeShift_jointMeasurable S p hp b w 0
  have hm1:Measurable (fun v:ℝ=> (a,v)):=measurable_const.prodMk measurable_id
  have hm:Measurable (fun v:ℝ=>actualRelativeBulkRateAt S p b w a v.toNNReal):=by
    simpa only [Function.comp_apply,zero_add] using hm0.comp hm1
  rw [intervalIntegrable_iff]
  haveI:IsFiniteMeasure (volume.restrict (uIoc (s:ℝ) (t:ℝ))):=by
    rcases le_total (s:ℝ) (t:ℝ) with h|h
    · rw [uIoc_of_le h];infer_instance
    · rw [uIoc_of_ge h];infer_instance
  exact Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable (p w)
    (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact relativeBulkRate_bound p hp b w _)
theorem actualRelativeBulkRateIntegral_rel (S:Finset ℤ) (p:ℤ→ℝ) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s d:NNReal):
    actualRelativeBulkRateIntegral S p b w a s (s+d)=∫v in 0..(d:ℝ),actualRelativeBulkRateAt S p b w a (s+v.toNNReal):=by
  unfold actualRelativeBulkRateIntegral
  have H:=intervalIntegral.integral_comp_add_left (a:=0) (b:=(d:ℝ)) (fun v:ℝ=>actualRelativeBulkRateAt S p b w a v.toNNReal) (s:ℝ)
  rw [add_zero] at H
  rw [NNReal.coe_add,←H]
  apply intervalIntegral.integral_congr
  intro v hv
  have hv0:v∈Set.Icc (0:ℝ) (d:ℝ):=by simpa only [Set.uIcc_of_le (show (0:ℝ)≤(d:ℝ) from d.2)] using hv
  have he:((s:ℝ)+v).toNNReal=s+v.toNNReal:=by
    apply NNReal.coe_injective
    change (((s:ℝ)+v).toNNReal:ℝ)=((s+v.toNNReal:NNReal):ℝ)
    rw [Real.coe_toNNReal _ (add_nonneg (show (0:ℝ)≤(s:ℝ) from s.2) hv0.1),NNReal.coe_add,Real.coe_toNNReal _ hv0.1]
  change actualRelativeBulkRateAt S p b w a ((s:ℝ)+v).toNNReal=actualRelativeBulkRateAt S p b w a (s+v.toNNReal)
  rw [he]
theorem actualRelativeBulkRateIntegral_add (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t u:NNReal):
    actualRelativeBulkRateIntegral S p b w a s t+actualRelativeBulkRateIntegral S p b w a t u=actualRelativeBulkRateIntegral S p b w a s u:=
  intervalIntegral.integral_add_adjacent_intervals (actualRelativeBulkRateTime_intervalIntegrable S p hp b w a s t) (actualRelativeBulkRateTime_intervalIntegrable S p hp b w a t u)
theorem actualRelativeBulkRateIntegral_measurable (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (b w:ℤ) (s t:NNReal) (hst:s≤t):
    Measurable (fun a=>actualRelativeBulkRateIntegral S p b w a s t):=by
  unfold actualRelativeBulkRateIntegral
  simp only [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
  have hm:Measurable (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>actualRelativeBulkRateAt S p b w z.1 z.2.toNNReal):=
    by simpa only [zero_add] using actualRelativeBulkRateTimeShift_jointMeasurable S p hp b w 0
  exact (StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc (s:ℝ) (t:ℝ))) hm.stronglyMeasurable).measurable
theorem actualRelativeBulkRateIntegral_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal):
    |actualRelativeBulkRateIntegral S p b w a s t|≤p w*|(t:ℝ)-(s:ℝ)|:=by
  rw [←Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun v _=>by rw [Real.norm_eq_abs];exact relativeBulkRate_bound p hp b w _)
#print axioms actualRelativeBulkRateTime_intervalIntegrable
#print axioms actualRelativeBulkRateIntegral_rel
#print axioms actualRelativeBulkRateIntegral_add
#print axioms actualRelativeBulkRateIntegral_measurable
#print axioms actualRelativeBulkRateIntegral_bound
end
end ASEP1D
