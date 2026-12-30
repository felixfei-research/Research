import ASEP1DLabSymmetricCountable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem labEnvGenerator_symRate (S:Finset ℤ) (p:ℤ→ℝ) (R L:ℤ) (F:(ℤ→Bool)→ℝ) (η:ℤ→Bool):
    labEnvGenerator S (lineSymRate p) R L F η=(labEnvGenerator S p R L F η+labEnvGenerator S (reversedLineRate p) R L F η)/2:=by
  unfold labEnvGenerator lineSymRate reversedLineRate
  rw [←Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z hz
  ring
theorem labEnvIntegral_continuous (S:Finset ℤ) (D:(ℤ→Bool)→ℝ) (hD:Measurable D) (J:ℝ) (hJ:∀η,|D η|≤J)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    Continuous (fun r:ℝ=>∫v in (0:ℝ)..((r.toNNReal:NNReal):ℝ),D (actualLabOccupation S a v.toNNReal)):=by
  let G:=fun v:NNReal=>D (actualLabOccupation S a v)
  have hMap:Measurable (fun v:NNReal=>((a,v):PathTime S)):=measurable_const.prodMk measurable_id
  have hState:= (actualLabOccupation_jointMeasurable S).comp hMap
  change Measurable (fun v:NNReal=>actualLabOccupation S a v) at hState
  have hG:Measurable G:=hD.comp hState
  have hI:∀s t:ℝ,IntervalIntegrable (fun v:ℝ=>G v.toNNReal) volume s t:=by
    intro s t
    rw [intervalIntegrable_iff]
    haveI:IsFiniteMeasure (volume.restrict (uIoc s t)):=by change IsFiniteMeasure (volume.restrict (Ioc (min s t) (max s t)));infer_instance
    apply Integrable.of_bound (hG.comp (show Measurable Real.toNNReal by fun_prop)).stronglyMeasurable.aestronglyMeasurable J
    exact Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact hJ _
 
  have H:= (intervalIntegral.continuous_primitive hI 0).comp (NNReal.continuous_coe.comp (show Continuous Real.toNNReal by fun_prop))
  simpa only [Function.comp_def] using H
#print axioms labEnvGenerator_symRate
#print axioms labEnvIntegral_continuous
end
end ASEP1D
