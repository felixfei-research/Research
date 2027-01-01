import RobinPolarBochner
import RobinPolarIterated
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]

theorem polar_integrable (c : Point dim) {F : Point dim→ℝ} (hF : Measurable F) (hI : Integrable F) :
    Integrable (fun p : Sphere dim × Ioi (0:ℝ)=>F (c+p.2.val • p.1.val))
       ((sphereMeasure dim).prod (Measure.volumeIoiPow (dim-1))) := by
  constructor
  · exact (hF.comp (by fun_prop)).aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_enorm]
    have H := hI.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm,polar_full_lintegral c] at H
    exact H

theorem polar_full_integral_iterated (c : Point dim) {F : Point dim→ℝ} (hF : Measurable F) (hI : Integrable F) :
    (∫ x,F x) = ∫ θ : Sphere dim,
      ∫ r : Ioi (0:ℝ),F (c+r.val • θ.val) ∂Measure.volumeIoiPow (dim-1) ∂sphereMeasure dim := by
  rw [polar_full_integral c]
  exact integral_prod _ (polar_integrable c hF hI)
#print axioms polar_integrable
#print axioms polar_full_integral_iterated
end RobinFull
