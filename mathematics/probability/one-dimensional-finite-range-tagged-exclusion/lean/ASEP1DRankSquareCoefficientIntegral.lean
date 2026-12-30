import ASEP1DRankSquareCoefficientTimeMeasurable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem actualRankSquareCoefficientTime_intervalIntegrable (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal):
    IntervalIntegrable (fun v:ℝ=>actualRankSquareCoefficientAt S p a v.toNNReal) volume (s:ℝ) (t:ℝ):=by
  have hm0:=actualRankSquareCoefficientTimeShift_jointMeasurable S p hp 0
  have hm1:Measurable (fun v:ℝ=> (a,v)):=measurable_const.prodMk measurable_id
  have hm:Measurable (fun v:ℝ=>actualRankSquareCoefficientAt S p a v.toNNReal):=by
    simpa only [Function.comp_apply,zero_add] using hm0.comp hm1
  rw [intervalIntegrable_iff]
  haveI:IsFiniteMeasure (volume.restrict (uIoc (s:ℝ) (t:ℝ))):=by
    rcases le_total (s:ℝ) (t:ℝ) with h|h
    · rw [uIoc_of_le h];infer_instance
    · rw [uIoc_of_ge h];infer_instance
  exact Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable (rankSquareCoefficientBound S p)
    (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact rankSquareCoefficient_bound S p hp _)
theorem actualRankSquareCoefficientIntegral_rel (S:Finset ℤ) (p:ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s d:NNReal):
    actualRankSquareCoefficientIntegral S p a s (s+d)=∫v in 0..(d:ℝ),actualRankSquareCoefficientAt S p a (s+v.toNNReal):=by
  unfold actualRankSquareCoefficientIntegral
  have H:=intervalIntegral.integral_comp_add_left (a:=0) (b:=(d:ℝ)) (fun v:ℝ=>actualRankSquareCoefficientAt S p a v.toNNReal) (s:ℝ)
  rw [add_zero] at H
  rw [NNReal.coe_add,←H]
  apply intervalIntegral.integral_congr
  intro v hv
  have hv0:v∈Set.Icc (0:ℝ) (d:ℝ):=by simpa only [Set.uIcc_of_le (show (0:ℝ)≤(d:ℝ) from d.2)] using hv
  have he:((s:ℝ)+v).toNNReal=s+v.toNNReal:=by
    apply NNReal.coe_injective
    change (((s:ℝ)+v).toNNReal:ℝ)=((s+v.toNNReal:NNReal):ℝ)
    rw [Real.coe_toNNReal _ (add_nonneg (show (0:ℝ)≤(s:ℝ) from s.2) hv0.1),NNReal.coe_add,Real.coe_toNNReal _ hv0.1]
  change actualRankSquareCoefficientAt S p a ((s:ℝ)+v).toNNReal=actualRankSquareCoefficientAt S p a (s+v.toNNReal)
  rw [he]
theorem actualRankSquareCoefficientIntegral_add (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t u:NNReal):
    actualRankSquareCoefficientIntegral S p a s t+actualRankSquareCoefficientIntegral S p a t u=actualRankSquareCoefficientIntegral S p a s u:=
  intervalIntegral.integral_add_adjacent_intervals (actualRankSquareCoefficientTime_intervalIntegrable S p hp a s t) (actualRankSquareCoefficientTime_intervalIntegrable S p hp a t u)
theorem actualRankSquareCoefficientIntegral_measurable (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (s t:NNReal) (hst:s≤t):
    Measurable (fun a=>actualRankSquareCoefficientIntegral S p a s t):=by
  unfold actualRankSquareCoefficientIntegral
  simp only [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
  have hm:Measurable (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>actualRankSquareCoefficientAt S p z.1 z.2.toNNReal):=
    by simpa only [zero_add] using actualRankSquareCoefficientTimeShift_jointMeasurable S p hp 0
  exact (StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc (s:ℝ) (t:ℝ))) hm.stronglyMeasurable).measurable
theorem actualRankSquareCoefficientIntegral_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal):
    |actualRankSquareCoefficientIntegral S p a s t|≤rankSquareCoefficientBound S p*|(t:ℝ)-(s:ℝ)|:=by
  rw [←Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun v _=>by rw [Real.norm_eq_abs];exact rankSquareCoefficient_bound S p hp _)
#print axioms actualRankSquareCoefficientTime_intervalIntegrable
#print axioms actualRankSquareCoefficientIntegral_rel
#print axioms actualRankSquareCoefficientIntegral_add
#print axioms actualRankSquareCoefficientIntegral_measurable
#print axioms actualRankSquareCoefficientIntegral_bound
end
end ASEP1D
