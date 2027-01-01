import RobinPlaneChart
import RobinAxialWeakFlux
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal InnerProductSpace Topology
namespace RobinFull
set_option maxHeartbeats 600000
def planarZeroFunc (K : Region 2) (f : Point 2→ℝ) : (ℝ×ℝ)→ℝ :=
  (K.carrier.indicator f) ∘ robinPlaneCLE.symm

theorem planar_zero_func_integrable (K : Region 2) {f : Point 2→ℝ} (hf : Integrable f (BulkMeasure K.carrier)) :
    Integrable (planarZeroFunc K f) volume := by
  have H : Integrable (K.carrier.indicator f) volume :=
    (integrable_indicator_iff K.open_carrier.measurableSet).2 hf
  exact ((SharpSteklov.euclideanCoordinates_volumePreserving.symm SharpSteklov.euclideanCoordinates).integrable_comp_emb
    SharpSteklov.euclideanCoordinates.symm.measurableEmbedding).2 H

theorem planar_zero_func_integral (K : Region 2) (f : Point 2→ℝ) :
    ∫ z,planarZeroFunc K f z=∫ z,f z ∂BulkMeasure K.carrier := by
  rw [←robin_plane_volumePreserving.integral_comp SharpSteklov.euclideanCoordinates.measurableEmbedding]
  rw [←integral_indicator K.open_carrier.measurableSet]
  apply integral_congr_ae
  exact ae_of_all _ fun z=>by
    unfold planarZeroFunc
    change K.carrier.indicator f (robinPlaneCLE.symm (robinPlaneCLE z))=K.carrier.indicator f z
    rw [ContinuousLinearEquiv.symm_apply_apply]

theorem planar_zero_func_fst_mul (K : Region 2) (f : Point 2→ℝ) (g : ℝ→ℝ) (z : ℝ×ℝ) :
    planarZeroFunc K (fun x=>g (x 0)*f x) z=g z.1*planarZeroFunc K f z := by
  unfold planarZeroFunc
  rw [Function.comp_apply,Function.comp_apply]
  by_cases hz : robinPlaneCLE.symm z∈K.carrier
  · rw [indicator_of_mem hz,indicator_of_mem hz]
    change g z.1*f (robinPlaneCLE.symm z)=_
    rfl
  · rw [indicator_of_notMem hz,indicator_of_notMem hz,mul_zero]
#print axioms planar_zero_func_integrable
#print axioms planar_zero_func_integral
#print axioms planar_zero_func_fst_mul
end RobinFull
