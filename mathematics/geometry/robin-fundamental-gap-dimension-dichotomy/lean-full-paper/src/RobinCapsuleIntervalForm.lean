import RobinCapsuleIntervalSurface
import RobinCapsuleSmoothMassEnergy
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
set_option maxHeartbeats 2000000
def capScalarMass (a:ℝ) (f:ℝ→ℝ):ℝ:=∫ x in Ioo (-a) a,f x^2
def capScalarForm (a β:ℝ) (f:ℝ→ℝ):ℝ:=(∫ x in Ioo (-a) a,(deriv f x)^2)+β*(f (-a)^2+f a^2)
theorem cap_interval_smooth_mass (a:ℝ) (ha:0<a) (f:Point 1→ℝ) (hf:ContDiff ℝ 1 f):
    ‖H1Mass (capIntervalBody a ha).region (H1SmoothValue (capIntervalBody a ha).region f hf)‖^2=
      capScalarMass a (fun x=>f (capIntervalCoord.symm x)) := by
  rw [cap_smooth_mass]
  exact cap_interval_bulk a ha _
theorem cap_interval_smooth_form (a β:ℝ) (ha:0<a) (f:Point 1→ℝ) (hf:ContDiff ℝ 1 f):
    robinActualQ (capIntervalBody a ha) β (H1SmoothValue (capIntervalBody a ha).region f hf)=
      capScalarForm a β (fun x=>f (capIntervalCoord.symm x)) := by
  rw [cap_smooth_energy,cap_interval_surface_integral a ha (hf.continuous.pow 2)]
  unfold capScalarForm
  congr 1
  rw [cap_interval_bulk a ha]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by
    change gradientSq f (capIntervalCoord.symm x)=(deriv (fun x=>f (capIntervalCoord.symm x)) x)^2
    rw [cap_interval_deriv f hf];simp [gradientSq,Fin.sum_univ_one]
theorem cap_interval_lift_mass (a:ℝ) (ha:0<a) {f:ℝ→ℝ} (hf:ContDiff ℝ 1 f):
    ‖H1Mass (capIntervalBody a ha).region (H1SmoothValue (capIntervalBody a ha).region (f∘capIntervalCoord) (hf.comp capIntervalCoord.toContinuousLinearEquiv.contDiff))‖^2=capScalarMass a f := by
  rw [cap_interval_smooth_mass]
  simp [capScalarMass]
theorem cap_interval_lift_form (a β:ℝ) (ha:0<a) {f:ℝ→ℝ} (hf:ContDiff ℝ 1 f):
    robinActualQ (capIntervalBody a ha) β (H1SmoothValue (capIntervalBody a ha).region (f∘capIntervalCoord) (hf.comp capIntervalCoord.toContinuousLinearEquiv.contDiff))=capScalarForm a β f := by
  rw [cap_interval_smooth_form]
  have E:(fun x=>(f∘capIntervalCoord) (capIntervalCoord.symm x))=f:=by funext x;simp
  rw [E]
#print axioms cap_interval_smooth_mass
#print axioms cap_interval_smooth_form
#print axioms cap_interval_lift_mass
#print axioms cap_interval_lift_form
end RobinFull
