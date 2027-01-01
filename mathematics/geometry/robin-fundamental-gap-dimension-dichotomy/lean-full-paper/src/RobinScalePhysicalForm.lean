import RobinScaleTraceEnergy
import RobinScaleH1Bijective
import RobinEnergyBilinear
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 800000
def robinActualQ (K : CenteredRegion dim) (β : ℝ) (u : H1 K.region) : ℝ :=
  (∑ i : Fin dim,‖partialMap K.region.carrier i u.val‖^2)+β*‖H1Trace K u‖^2

theorem robin_actual_Q_nonnegative (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β) (u : H1 K.region) :
    0≤robinActualQ K β u := by
  unfold robinActualQ
  positivity

theorem robin_scale_power_surface (a : ℝ) (ha : 0<a) (hd : 0<dim) :
    a^(dim-1)=a^dim*a⁻¹ := by
  have H : dim=(dim-1)+1 := by omega
  conv_rhs => lhs; rw [H,pow_succ]
  rw [mul_assoc,mul_inv_cancel₀ ha.ne',mul_one]

theorem robin_actual_Q_scale (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim) (β : ℝ) (u : H1 K.region) :
    robinActualQ (scaledCentered K a ha) β (scaleH1 K.region a ha u)=
      (a^dim*a⁻¹^2)*robinActualQ K (a*β) u := by
  let D := scaledCentered K a ha
  have hG (i : Fin dim) : ‖partialMap D.region.carrier i (scaleH1 K.region a ha u).val‖^2=
      (a^dim*a⁻¹^2)*‖partialMap K.region.carrier i u.val‖^2 :=
    scale_graph_partial_sq K.region a ha u.val i
  have hT := scale_trace_sq K a ha hd u
  unfold robinActualQ
  change (∑ i : Fin dim,‖partialMap D.region.carrier i (scaleH1 K.region a ha u).val‖^2)+
    β*‖H1Trace D (scaleH1 K.region a ha u)‖^2=_
  simp_rw [hG]
  rw [←Finset.mul_sum,hT,robin_scale_power_surface a ha hd]
  have h : a⁻¹*a=1 := inv_mul_cancel₀ ha.ne'
  calc
    _ = (a^dim*a⁻¹^2)*(∑ i : Fin dim,‖partialMap K.region.carrier i u.val‖^2)+
        a^dim*a⁻¹*β*‖H1Trace K u‖^2 := by ring
    _ = (a^dim*a⁻¹^2)*((∑ i : Fin dim,‖partialMap K.region.carrier i u.val‖^2)+(a*β)*‖H1Trace K u‖^2) := by
      have H : a^dim*a⁻¹*β = (a^dim*a⁻¹^2)*(a*β) := by calc
        _ = a^dim*a⁻¹*(a⁻¹*a)*β := by rw [h,mul_one]
        _ = _ := by ring
      rw [H]
      ring
#print axioms robin_actual_Q_nonnegative
#print axioms robin_actual_Q_scale
end RobinFull
