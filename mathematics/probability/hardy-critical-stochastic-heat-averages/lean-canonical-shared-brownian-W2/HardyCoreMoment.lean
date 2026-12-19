import HardyGaussianCore
import Mathlib.Analysis.InnerProductSpace.Basic
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace HardyShortTime

theorem inverse_square_core {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    (hneg : MeasurePreserving (fun w : E => -w) μ μ) (z : E) (hz : 0 < ‖z‖)
    (hK : IntegrableOn (fun w => 1/‖z+w‖^2-1/‖z‖^2) {w : E | ‖w‖ ≤ ‖z‖/2} μ)
    (hI : IntegrableOn (fun w => ⟪z, w⟫) {w : E | ‖w‖ ≤ ‖z‖/2} μ)
    (hV : IntegrableOn (fun w => ‖w‖^2) {w : E | ‖w‖ ≤ ‖z‖/2} μ) :
    |∫ w in {w : E | ‖w‖ ≤ ‖z‖/2}, (1/‖z+w‖^2-1/‖z‖^2) ∂μ| ≤
      (26/‖z‖^4) * ∫ w in {w : E | ‖w‖ ≤ ‖z‖/2}, ‖w‖^2 ∂μ := by
  let S : Set E := {w | ‖w‖ ≤ ‖z‖/2}
  let f : E → ℝ := fun w => 1/‖z+w‖^2-1/‖z‖^2
  let L : E → ℝ := fun w => (2/‖z‖^4)*⟪z, w⟫
  have hL : IntegrableOn L S μ := hI.const_mul _
  have hS : MeasurableSet S := isClosed_le continuous_norm continuous_const |>.measurableSet
  have hzero : (∫ w in S,L w ∂μ) = 0 := by
    rw [show L = fun w => (2/‖z‖^4)*⟪z, w⟫ from rfl,integral_const_mul,
      centered_core_linear_zero μ hneg (fun w => ⟪z, w⟫) (fun w => inner_neg_right _ _)]
    simp
  have hsum : (∫ w in S, f w + L w ∂μ) = (∫ w in S, f w ∂μ) := by
    rw [integral_add hK hL,hzero,add_zero]
  change |∫ w in S, f w ∂μ| ≤ _
  rw [← hsum, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans ?_
  apply setIntegral_mono_on (hK.add hL).abs (hV.const_mul _) hS
  intro w hw
  have hh : ‖z‖ / 2 ≤ ‖z+w‖ := by
    have hw' : ‖w‖ ≤ ‖z‖/2 := hw
    have hn : ‖z‖ ≤ ‖z+w‖+‖w‖ := by simpa using (norm_add_le (z+w) (-w))
    linarith
  have hnorm : ‖z+w‖^2 = ‖z‖^2+2*⟪z, w⟫+‖w‖^2 := by rw [norm_add_sq_real]
  have hh' := inverse_sq_taylor hz (norm_nonneg w) hw (abs_real_inner_le_norm z w) hh hnorm
  have hvv : 26 / ‖z‖^4 * ‖w‖^2 = 26 * ‖w‖^2 / ‖z‖^4 := by ring
  rw [hvv]
  convert hh' using 1 <;> try simp only [Pi.add_apply, L] <;> try (congr 1) <;> ring
end HardyShortTime
