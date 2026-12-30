import ASEP1DAmbientRateCutoffBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem relativeArrowRateAt_jointMeasurable (S:Finset ℤ) (p:ℤ→ℝ) (b:ℤ) (i:{z:Site//z∈embeddedSupport S}):
    Measurable (fun q:PathTime S=>relativeArrowRateAt S p b i q.1 q.2):=by
  unfold relativeArrowRateAt
  split_ifs
  · exact actualTagArrowRateAt_jointMeasurable S p i
  · exact actualRelativeBulkRateAt_jointMeasurable S p b i.val.1
theorem relativeArrowRateAt_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (b:ℤ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):
    |relativeArrowRateAt S p b i a t|≤p i.val.1:=by
  unfold relativeArrowRateAt;split_ifs
  · have h:=actualTagArrowRate_bound S p hp i a t
    have he:embeddedRate p i.val=p i.val.1:=by unfold embeddedRate;rw [embeddedDirection_line S i];rfl
    rwa [he] at h
  · exact relativeBulkRate_bound p hp b i.val.1 _
theorem ambientRateCutoff_jointMeasurable (S:Finset ℤ) (p:ℤ→ℝ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (φ:ℝ→ℝ) (hφ:Measurable φ) (K:ℕ):
    Measurable (fun q:PathTime S=>ambientRateCutoff S p F φ q.1 q.2 K):=by
  unfold ambientRateCutoff
  apply Finset.measurable_sum;intro i hi
  apply Finset.measurable_sum;intro b hb
  exact (hφ.comp (ambientArrowCoefficientAdapted_jointMeasurable S b i.val.1 F hF)).mul (relativeArrowRateAt_jointMeasurable S p b i)
theorem ambientTransformedGenerator_measurable (S:Finset ℤ) (p:ℤ→ℝ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (φ:ℝ→ℝ) (hφ:Measurable φ) (R L:ℤ):
    Measurable (ambientTransformedGenerator S p F φ R L):=by
  unfold ambientTransformedGenerator
  apply Finset.measurable_sum;intro i hi
  apply Finset.measurable_sum;intro u hu
  exact measurable_const.mul (hφ.comp ((hF.comp (orderArrowUpdate_measurable u i.val.1)).sub hF))
theorem jointlyMeasurable_intervalIntegral {Ω:Type*} [MeasurableSpace Ω] (g:Ω→NNReal→ℝ) (hg:Measurable (Function.uncurry g)) (s t:NNReal) (hst:s≤t):
    Measurable (fun a=>∫v in (s:ℝ)..(t:ℝ),g a v.toNNReal):=by
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
  have hm:Measurable (fun q:Ω×ℝ=>g q.1 q.2.toNNReal):=hg.comp (measurable_fst.prodMk ((show Measurable Real.toNNReal by fun_prop).comp measurable_snd))
  exact (StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc (s:ℝ) (t:ℝ))) hm.stronglyMeasurable).measurable
theorem boundedTime_intervalIntegrable (g:NNReal→ℝ) (hg:Measurable g) (C:ℝ) (hC:∀v,|g v|≤C) (s t:NNReal):
    IntervalIntegrable (fun v:ℝ=>g v.toNNReal) volume (s:ℝ) (t:ℝ):=by
  rw [intervalIntegrable_iff]
  haveI:IsFiniteMeasure (volume.restrict (uIoc (s:ℝ) (t:ℝ))):=by
    rcases le_total (s:ℝ) (t:ℝ) with h|h
    · rw [uIoc_of_le h];infer_instance
    · rw [uIoc_of_ge h];infer_instance
  exact Integrable.of_bound (hg.comp (show Measurable Real.toNNReal by fun_prop)).stronglyMeasurable.aestronglyMeasurable C
    (Eventually.of_forall fun v=>by simpa [Real.norm_eq_abs] using hC v.toNNReal)
#print axioms relativeArrowRateAt_jointMeasurable
#print axioms relativeArrowRateAt_bound
#print axioms ambientRateCutoff_jointMeasurable
#print axioms ambientTransformedGenerator_measurable
#print axioms jointlyMeasurable_intervalIntegral
#print axioms boundedTime_intervalIntegrable
end
end ASEP1D
