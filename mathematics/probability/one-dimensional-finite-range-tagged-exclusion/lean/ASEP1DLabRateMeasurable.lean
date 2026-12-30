import ASEP1DLabRateCutoffBound
import ASEP1DAmbientRateMeasurable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem labArrowUpdate_measurable (u w:ℤ):Measurable (fun η:ℤ→Bool=>labArrowUpdate η u w):=by
  unfold labArrowUpdate
  have ha:MeasurableSet {η:ℤ→Bool|η u=true}:=(show Measurable (fun η:ℤ→Bool=>η u) from measurable_pi_apply u) (measurableSet_singleton true)
  have hb:MeasurableSet {η:ℤ→Bool|η (u+w)=false}:=(show Measurable (fun η:ℤ→Bool=>η (u+w)) from measurable_pi_apply (u+w)) (measurableSet_singleton false)
  exact Measurable.ite (ha.inter hb) (ordinaryJump_variable_measurable id (fun _=>u) w measurable_id measurable_const) measurable_id
theorem labRateCutoff_jointMeasurable (S:Finset ℤ) (p:ℤ→ℝ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (φ:ℝ→ℝ) (hφ:Measurable φ) (K:ℕ):
    Measurable (fun q:PathTime S=>labRateCutoff S p F φ q.1 q.2 K):=by
  unfold labRateCutoff
  apply Finset.measurable_sum;intro i hi
  apply Finset.measurable_sum;intro b hb
  exact (hφ.comp (labArrowCoefficient_jointMeasurable S b i.val.1 F hF)).mul (relativeArrowRateAt_jointMeasurable S p b i)
theorem labTransformedGenerator_measurable (S:Finset ℤ) (p:ℤ→ℝ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (φ:ℝ→ℝ) (hφ:Measurable φ) (R L:ℤ):
    Measurable (labTransformedGenerator S p F φ R L):=by
  unfold labTransformedGenerator
  apply Finset.measurable_sum;intro i hi
  apply Finset.measurable_sum;intro u hu
  exact measurable_const.mul (hφ.comp ((hF.comp (labArrowUpdate_measurable u i.val.1)).sub hF))
#print axioms labArrowUpdate_measurable
#print axioms labRateCutoff_jointMeasurable
#print axioms labTransformedGenerator_measurable
end
end ASEP1D
