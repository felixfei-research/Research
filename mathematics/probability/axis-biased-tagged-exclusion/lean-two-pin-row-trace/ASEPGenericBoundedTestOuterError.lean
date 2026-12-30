import ASEPGenericBrownianVectorBorel
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepGenericBoundedTestOuterError {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (f g:Ω→ℂ)(hf:AEStronglyMeasurable f μ)(hg:AEStronglyMeasurable g μ)
    (B d:ℝ)(hB:0≤B)(hd:0≤d)(hfB:∀z,‖f z‖≤B)(hgB:∀z,‖g z‖≤B)
    (S:Set Ω)(hS:∀ᵐz∂μ,z∉S→‖f z-g z‖≤d):
    ‖(∫z,f z ∂μ)-(∫z,g z ∂μ)‖≤d+2*B*μ.real S:=by
  let q:=fun z=>f z-g z
  have hq:AEStronglyMeasurable q μ:=hf.sub hg
  let E:Set Ω:={z|d<‖hq.mk q z‖}
  have hE:MeasurableSet E:=measurableSet_lt measurable_const hq.stronglyMeasurable_mk.measurable.norm
  have hES:μ E≤μ S:=by
    apply measure_mono_ae
    filter_upwards [hq.ae_eq_mk,hS] with z hz hzS hzE
    by_contra hs
    change d<‖hq.mk q z‖ at hzE
    rw [←hz] at hzE
    exact (not_lt_of_ge (hzS hs)) hzE
  have hbound:∀ᵐz∂μ,‖q z‖≤d+E.indicator (fun _=>2*B) z:=by
    filter_upwards [hq.ae_eq_mk] with z hz
    by_cases he:z∈E
    · rw [Set.indicator_of_mem he]
      exact (norm_sub_le _ _).trans (by linarith [hfB z,hgB z])
    · rw [Set.indicator_of_notMem he,add_zero]
      exact le_of_not_gt (fun hb=>he (by simpa [E,←hz] using hb))
  rw [←integral_sub (Integrable.of_bound hf B (Eventually.of_forall hfB)) (Integrable.of_bound hg B (Eventually.of_forall hgB))]
  calc
    _≤∫z,d+E.indicator (fun _=>2*B) z ∂μ:=norm_integral_le_of_norm_le ((integrable_const d).add ((integrable_const _).indicator hE)) hbound
    _=d+2*B*μ.real E:=by rw [integral_add (integrable_const d) ((integrable_const _).indicator hE),integral_indicator hE,integral_const,integral_const];simp [measureReal_def,smul_eq_mul,mul_comm,Measure.restrict_apply_univ]
    _≤_:=add_le_add_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) hES) (by positivity)) _
#print axioms asepGenericBoundedTestOuterError
end
end ASEPTwoPin
