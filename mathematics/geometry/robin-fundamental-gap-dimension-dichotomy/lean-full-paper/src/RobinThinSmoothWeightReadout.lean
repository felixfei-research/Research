import RobinThinActualTransverse
import RobinSmoothWeightIdentity
import RobinAxialMultiplier
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 800000
theorem thin_axial_multiplier_defect (k : ℕ) (K : Region (k+3)) (u : H1 K) (f : ℝ→ℝ)
    (hf : ContDiff ℝ 1 f) (C : ℝ) (hC : 0≤C) (h0 : ∀ t,|f t|≤C) (h1 : ∀ t,|deriv f t|≤C) :
    (∑ i : Fin (k+3),‖mulBulkDerivative K (axialMultiplier 0 f hf C hC h0 h1) i (H1Mass K u)‖^2)=
      ∫ z,(deriv f (z 0)*H1Mass K u z)^2 ∂BulkMeasure K.carrier := by
  let m:=axialMultiplier (0:Fin (k+3)) f hf C hC h0 h1
  have H (i : Fin (k+3)) :
      ‖mulBulkDerivative K m i (H1Mass K u)‖^2=∫ z,((if i=0 then deriv f (z 0) else 0)*H1Mass K u z)^2 ∂BulkMeasure K.carrier := by
    rw [EndoConnected.endo_Lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [robin_mul_ae (BulkMeasure K.carrier) (bulkPartial i m.f)
      (partial_continuous m.diff i).aestronglyMeasurable m.C m.nonneg (Eventually.of_forall (m.gradBound i)) (H1Mass K u)] with z hz
    change (mulBulkDerivative K m i (H1Mass K u) z)^2=_
    rw [show mulBulkDerivative K m i (H1Mass K u) z=bulkPartial i m.f z*H1Mass K u z from hz]
    change (bulkPartial i (fun z=>f (z 0)) z*H1Mass K u z)^2=_
    rw [bulk_partial_axial 0 i hf]
  change (∑ i : Fin (k+3),‖mulBulkDerivative K m i (H1Mass K u)‖^2)=_
  simp_rw [H]
  rw [Fin.sum_univ_succ]
  simp
theorem thin_axial_weight_identity (k : ℕ) (K : CenteredRegion (k+3)) {β E : ℝ} (u : H1 K.region) (hu : WeakRobinEigen K β E u)
    (f : ℝ→ℝ) (hf : ContDiff ℝ 1 f) (C : ℝ) (hC : 0≤C) (h0 : ∀ t,|f t|≤C) (h1 : ∀ t,|deriv f t|≤C) :
    let m:=axialMultiplier (0:Fin (k+3)) f hf C hC h0 h1
    robinActualQ K β (mulH1 K.region m u)-E*‖H1Mass K.region (mulH1 K.region m u)‖^2=
      ∫ z,(deriv f (z 0)*H1Mass K.region u z)^2 ∂BulkMeasure K.region.carrier := by
  dsimp only
  rw [smooth_weight_eigen_identity K u hu,thin_axial_multiplier_defect]
theorem thin_axial_weight_mass_sq (k : ℕ) (K : Region (k+3)) (u : H1 K) (f : ℝ→ℝ)
    (hf : ContDiff ℝ 1 f) (C : ℝ) (hC : 0≤C) (h0 : ∀ t,|f t|≤C) (h1 : ∀ t,|deriv f t|≤C) :
    ‖H1Mass K (mulH1 K (axialMultiplier 0 f hf C hC h0 h1) u)‖^2=
      ∫ z,(f (z 0)*H1Mass K u z)^2 ∂BulkMeasure K.carrier := by
  rw [EndoConnected.endo_Lp_norm_sq]
  apply integral_congr_ae
  filter_upwards [smooth_mul_mass_ae K (axialMultiplier 0 f hf C hC h0 h1) u] with z hz
  rw [hz]
  rfl
#print axioms thin_axial_multiplier_defect
#print axioms thin_axial_weight_identity
#print axioms thin_axial_weight_mass_sq
end RobinFull
