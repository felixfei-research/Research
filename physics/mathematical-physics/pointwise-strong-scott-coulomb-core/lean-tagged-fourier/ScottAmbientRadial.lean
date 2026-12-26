import ScottRadialKernelProvider
import ScottActualPointwiseInterpolation
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.L2Space

namespace ScottActual
noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

theorem ambient_radial_base_integral :
    Integrable (fun k : Space => ScottTagged.baseRadial ‖k‖) ∧
    (∫ k : Space, ScottTagged.baseRadial ‖k‖) ≤ 6 * unitVolume := by
  have h := ScottTagged.actual_radial_base_bound
  constructor
  · rw [integrable_fun_norm_addHaar volume]
    simpa [finrank_euclideanSpace_fin,smul_eq_mul] using h.1
  · rw [integral_fun_norm_addHaar volume ScottTagged.baseRadial]
    simp only [finrank_euclideanSpace_fin, Nat.reduceSubDiff, nsmul_eq_mul,smul_eq_mul]
    change 3 * (unitVolume * (∫ r in Ioi 0, r^2*ScottTagged.baseRadial r)) ≤ 6*unitVolume
    nlinarith [mul_le_mul_of_nonneg_left h.2 unitVolume_pos.le]

theorem ambient_radial_difference_integral {h:ℝ} (hh:0<h) :
    Integrable (fun k : Space => ScottTagged.fourierRadial h ‖k‖) ∧
    (∫ k : Space, ScottTagged.fourierRadial h ‖k‖) ≤ 15 * unitVolume * h := by
  have H:= ScottTagged.actual_radial_fourier_bound hh
  constructor
  · rw [integrable_fun_norm_addHaar volume]
    simpa [finrank_euclideanSpace_fin,smul_eq_mul] using H.1
  · rw [integral_fun_norm_addHaar volume (ScottTagged.fourierRadial h)]
    simp only [finrank_euclideanSpace_fin, Nat.reduceSubDiff, nsmul_eq_mul,smul_eq_mul]
    change 3 * (unitVolume * (∫ r in Ioi 0, r^2*ScottTagged.fourierRadial h r)) ≤ 15*unitVolume*h
    nlinarith [mul_le_mul_of_nonneg_left H.2 unitVolume_pos.le]

end
end ScottActual
#print axioms ScottActual.ambient_radial_base_integral
#print axioms ScottActual.ambient_radial_difference_integral
