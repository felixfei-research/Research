import ASEP1DLabQuadratureConvergence
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labQuadIntegral_tendsto (s t:NNReal) (hst:s≤t) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C) (a:LabTrajectory)
    (hRight:∀u:NNReal,∃r:NNReal,u<r∧∀v:NNReal,u≤v→v<r→F (a v)=F (a u)):
    Tendsto (fun n=>labQuadIntegral s t n F a) atTop (𝓝 (∫v in (s:ℝ)..(t:ℝ),F (a v.toNNReal))) :=by
  simp_rw [labQuadIntegral,intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
  let ν:=volume.restrict (Ioc (s:ℝ) (t:ℝ))
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  apply tendsto_integral_of_dominated_convergence (μ:=ν) (fun _=>C)
  · intro n
    have M:=labQuadValue_future s t hst n F hF
    letI:MeasurableSpace LabTrajectory:=labFuture s
    exact (M.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact hC _
  · have hv:∀ᵐv∂ν,v∈Ioc (s:ℝ) (t:ℝ):=ae_restrict_mem measurableSet_Ioc
    filter_upwards [hv] with v hv
    exact tendsto_const_nhds.congr' ((labQuadValue_eventually s t F a hRight v hv).mono fun n hn=>hn.symm)
def labTrajectoryIntegral (s t:NNReal) (F:(ℤ→Bool)→ℝ) (a:LabTrajectory):ℝ:=
  Filter.limsup (fun n=>labQuadIntegral s t n F a) atTop
theorem labTrajectoryIntegral_future (s t:NNReal) (hst:s≤t) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    @Measurable _ _ (labFuture s) _ (labTrajectoryIntegral s t F):=by
  letI:MeasurableSpace LabTrajectory:=labFuture s
  exact Measurable.limsup (fun n=>labQuadIntegral_future s t hst n F hF)
theorem labTrajectoryIntegral_past (s t:NNReal) (hst:s≤t) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    @Measurable _ _ (labPast t) _ (labTrajectoryIntegral s t F):=by
  letI:MeasurableSpace LabTrajectory:=labPast t
  exact Measurable.limsup (fun n=>labQuadIntegral_past s t hst n F hF)
theorem labTrajectoryIntegral_exact (s t:NNReal) (hst:s≤t) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C) (a:LabTrajectory)
    (hRight:∀u:NNReal,∃r:NNReal,u<r∧∀v:NNReal,u≤v→v<r→F (a v)=F (a u)):
    labTrajectoryIntegral s t F a=(∫v in (s:ℝ)..(t:ℝ),F (a v.toNNReal)):=by
  exact (labQuadIntegral_tendsto s t hst F hF C hC a hRight).limsup_eq
#print axioms labQuadIntegral_tendsto
#print axioms labTrajectoryIntegral_future
#print axioms labTrajectoryIntegral_past
#print axioms labTrajectoryIntegral_exact
end
end ASEP1D
