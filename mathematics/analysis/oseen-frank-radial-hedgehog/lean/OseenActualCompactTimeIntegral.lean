import OseenActualStabilityAlgebra
import Mathlib.Analysis.Calculus.ParametricIntegral
open MeasureTheory Set Filter Metric
noncomputable section
namespace OseenStability
def timePD (F:ℝ×V→ℝ) (p:ℝ×V) : ℝ := fderiv ℝ F p (1,0)

theorem timePD_cont (F:ℝ×V→ℝ) (h:ContDiff ℝ 1 F) : Continuous (timePD F) :=
  (h.continuous_fderiv le_rfl).clm_apply continuous_const

theorem timePD_smooth (F:ℝ×V→ℝ) (h:ContDiff ℝ 2 F) : ContDiff ℝ 1 (timePD F) :=
  (h.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const

theorem actual_timePD (F:ℝ×V→ℝ) (h:ContDiff ℝ 1 F) (t:ℝ) (x:V) :
    HasDerivAt (fun s=>F (s,x)) (timePD F (t,x)) t := by
  have hp : HasDerivAt (fun s:ℝ=>(s,x)) (1,0) t :=
    (hasDerivAt_id t).prod (hasDerivAt_const t x)
  exact (h.differentiable (by norm_num) (t,x)).hasFDerivAt.comp_hasDerivAt t hp

set_option maxHeartbeats 800000 in
theorem compact_integral_timeDerivative (F:ℝ×V→ℝ) (K:Set V) (hK:IsCompact K)
    (h:ContDiff ℝ 1 F) (t:ℝ) :
    HasDerivAt (fun s=>∫ x in K,F (s,x)) (∫ x in K,timePD F (t,x)) t := by
  let μ:=volume.restrict K
  have hFcont (s:ℝ):Continuous (fun x:V=>F (s,x)) :=
    h.continuous.comp (continuous_const.prodMk continuous_id)
  have hGcont (s:ℝ):Continuous (fun x:V=>timePD F (s,x)) :=
    (timePD_cont F h).comp (continuous_const.prodMk continuous_id)
  have hMeas:MeasurableSet K:=hK.measurableSet
  obtain ⟨M,hM⟩:∃ M:ℝ,∀ p∈closedBall t 1 ×ˢ K, ‖timePD F p‖≤M :=
    (isCompact_closedBall t 1).prod hK |>.exists_bound_of_continuousOn (timePD_cont F h).continuousOn
  have hBound:∀ᵐ x ∂μ,∀ s∈ball t 1, ‖timePD F (s,x)‖≤M := by
    filter_upwards [ae_restrict_mem hMeas] with x hx
    intro s hs
    exact hM (s,x) ⟨ball_subset_closedBall hs,hx⟩
  have hInt:Integrable (fun x=>F (t,x)) μ :=
    (hFcont t).continuousOn.integrableOn_compact hK
  have hMInt:Integrable (fun _ : V=>M) μ := integrableOn_const (hK.measure_lt_top.ne)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (x₀:=t) (ε:=1)
    (bound:=fun _=>M) (F:=fun s x=>F (s,x)) (F':=fun s x=>timePD F (s,x)) (by norm_num)
    (Filter.Eventually.of_forall (fun s=>(hFcont s).aestronglyMeasurable)) hInt
    (hGcont t).aestronglyMeasurable hBound hMInt
    (Filter.Eventually.of_forall (fun x s _=>actual_timePD F h s x))).2

theorem compact_integral_secondDerivative (F:ℝ×V→ℝ) (K:Set V) (hK:IsCompact K)
    (h:ContDiff ℝ 2 F) (t:ℝ) :
    HasDerivAt (deriv (fun s=>∫ x in K,F (s,x))) (∫ x in K,timePD (timePD F) (t,x)) t := by
  have hh: deriv (fun s=>∫ x in K,F (s,x)) = fun s=>∫ x in K,timePD F (s,x) :=
    funext (fun s=>(compact_integral_timeDerivative F K hK (h.of_le (by norm_num)) s).deriv)
  rw [hh]
  exact compact_integral_timeDerivative (timePD F) K hK (timePD_smooth F h) t

#print axioms compact_integral_secondDerivative
end OseenStability
