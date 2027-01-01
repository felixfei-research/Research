import RobinGradientEnergy
import RobinScalePhysicalForm
import RobinSmoothGraphFacts
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal InnerProductSpace ContDiff
namespace RobinFull
open EndoConnected
variable {dim:ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1300000
theorem cap_smooth_mass (K:Region dim) (f:Point dim→ℝ) (hf:ContDiff ℝ 1 f):
    ‖H1Mass K (H1SmoothValue K f hf)‖^2=∫ z,f z^2 ∂BulkMeasure K.carrier := by
  rw [endo_Lp_norm_sq]
  apply integral_congr_ae
  filter_upwards [H1_smooth_mass_ae K f hf] with z hz
  rw [hz]
theorem cap_smooth_energy (K:CenteredRegion dim) (β:ℝ) (f:Point dim→ℝ) (hf:ContDiff ℝ 1 f):
    robinActualQ K β (H1SmoothValue K.region f hf)=(∫ z,gradientSq f z ∂BulkMeasure K.region.carrier)+β*(∫ z,f z^2 ∂surfaceMeasure K) := by
  let u:=H1SmoothValue K.region f hf
  have hG : Integrable (gradientSq f) (BulkMeasure K.region.carrier) :=
    (cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet
      (gradient_sq_continuous hf)).integrable (by norm_num)
  have hI : ENNReal.ofReal (∫ z,gradientSq f z ∂BulkMeasure K.region.carrier)=
      ENNReal.ofReal (∑ i : Fin dim,‖partialMap K.region.carrier i u.val‖^2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hG (ae_of_all _ (gradient_sq_nonneg f))]
    exact smooth_energy_norm K.region hf
  have hgrad : (∫ z,gradientSq f z ∂BulkMeasure K.region.carrier)=∑ i : Fin dim,‖partialMap K.region.carrier i u.val‖^2 :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (gradient_sq_nonneg f)) (Finset.sum_nonneg (fun i _=>sq_nonneg _))).mp hI
  have htrace : ‖H1Trace K u‖^2=∫ z,f z^2 ∂surfaceMeasure K := by
    rw [endo_Lp_norm_sq]
    exact integral_congr_ae ((H1_smooth_trace_ae K f hf).pow_const 2)
  change (∑ i : Fin dim,‖partialMap K.region.carrier i u.val‖^2)+β*‖H1Trace K u‖^2=_
  rw [←hgrad,htrace]
#print axioms cap_smooth_mass
#print axioms cap_smooth_energy
end RobinFull
