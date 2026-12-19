import LondonPhysicalGroup
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set Filter
open scoped BigOperators
namespace LondonUniform
noncomputable section

def neutralPairPotential (r : ℝ) (e x z : E3) : ℝ :=
  r⁻¹ + ‖r • e + z - x‖⁻¹ - ‖r • e + z‖⁻¹ - ‖r • e - x‖⁻¹

theorem actual_neutral_pair_uniform_bound
    (r : ℝ) (e x z : E3) (hr : 0<r) (he : ‖e‖=1)
    (hx : ‖x‖≤r/10) (hz : ‖z‖≤r/10) :
    |neutralPairPotential r e x z| ≤ 5/r := by
  have hNorm : ‖r • e‖=r := by rw [norm_smul,Real.norm_of_nonneg hr.le,he,mul_one]
  have hA : (4/5)*r≤‖r • e + z - x‖ := by
    have h₂ := norm_add_le (r • e+(z-x)) (-(z-x))
    have h₃ := norm_sub_le z x
    have hE : r • e + (z-x) + -(z-x) = r • e := by abel
    rw [hE,hNorm,norm_neg,← add_sub_assoc] at h₂
    linarith
  have hB : (4/5)*r≤‖r • e + z‖ := by
    have h := norm_add_le (r • e + z) (-z)
    rw [add_neg_cancel_right,hNorm,norm_neg] at h
    linarith
  have hC : (4/5)*r≤‖r • e - x‖ := by
    have h := norm_add_le (r • e - x) x
    rw [sub_add_cancel,hNorm] at h
    linarith
  have hP : 0<(4/5)*r := by positivity
  have iA := inv_anti₀ hP hA
  have iB := inv_anti₀ hP hB
  have iC := inv_anti₀ hP hC
  have hAbs (a b : ℝ) : |a-b| ≤ |a|+|b| := by
    simpa only [sub_zero,zero_sub,abs_neg] using (abs_sub_le a 0 b)
  unfold neutralPairPotential
  calc
    _ ≤ |r⁻¹ + ‖r • e + z - x‖⁻¹ - ‖r • e + z‖⁻¹| + |‖r • e - x‖⁻¹| := hAbs _ _
    _ ≤ (|r⁻¹ + ‖r • e + z - x‖⁻¹|+ |‖r • e + z‖⁻¹|)+ |‖r • e - x‖⁻¹| :=
      add_le_add_right (hAbs _ _) _
    _ = r⁻¹ + ‖r • e+z-x‖⁻¹ + ‖r • e+z‖⁻¹ + ‖r • e-x‖⁻¹ := by
      simp only [abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        abs_of_nonneg (add_nonneg (inv_nonneg.2 hr.le) (inv_nonneg.2 (norm_nonneg _)))]
    _ ≤ r⁻¹+3*((4/5)*r)⁻¹ := by linarith
    _ ≤ 5/r := by field_simp [hr.ne']; norm_num

theorem multiply_interaction_quadratic {X : Type*} [MeasurableSpace X] (μ : Measure X) (V ψ : X → ℝ)
    (B : ℝ) (hV : ∀ᵐ x ∂μ, |V x|≤B)
    (hψ : Integrable (fun x => ψ x^2) μ)
    (hP : Integrable (fun x => V x*ψ x^2) μ) :
    (∫ x,V x*ψ x^2 ∂μ) ≤ B*∫ x,ψ x^2 ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae hP (hψ.const_mul B)
  filter_upwards [hV] with x hx
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hx) (sq_nonneg _)

#print axioms actual_neutral_pair_uniform_bound
#print axioms multiply_interaction_quadratic
end
end LondonUniform
