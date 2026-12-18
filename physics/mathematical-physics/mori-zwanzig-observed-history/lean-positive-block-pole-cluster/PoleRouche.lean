import PoleCount
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

noncomputable section
namespace MZPoleCluster
open Set Filter Metric Complex
open scoped BigOperators Topology

theorem log_derivative_difference_on_circle {f g : ℂ → ℂ} (c : ℂ) {R : ℝ}
    (hR : 0≤R)
    (hf : AnalyticOnNhd ℂ f (sphere c R)) (hg : AnalyticOnNhd ℂ g (sphere c R))
    (hsmall : ∀ z∈sphere c R, ‖g z-f z‖ < ‖f z‖) :
    (∮ z in C(c,R), deriv g z/g z) = ∮ z in C(c,R), deriv f z/f z := by
  have hf0 z (hz : z∈sphere c R) : f z ≠ 0 := by
    intro E
    simpa [E,not_lt_of_ge (norm_nonneg _)] using hsmall z hz
  have hg0 z (hz : z∈sphere c R) : g z ≠ 0 := by
    intro E
    simpa [E] using hsmall z hz
  let u := fun z => g z/f z
  have H z (hz : z∈sphere c R) : HasDerivAt (fun z => Complex.log (u z))
      (deriv g z/g z - deriv f z/f z) z := by
    have he : u z = 1+(g z-f z)/f z := by dsimp [u]; field_simp [hf0 z hz] <;> ring
    have hnorm : ‖(g z-f z)/f z‖<1 := by
      rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr (hf0 z hz)),one_mul]
      exact hsmall z hz
    have nu : u z ∈ slitPlane := by rw [he]; exact mem_slitPlane_of_norm_lt_one hnorm
    have D := (hasDerivAt_log nu).comp z ((hg z hz).differentiableAt.hasDerivAt.div
      (hf z hz).differentiableAt.hasDerivAt (hf0 z hz))
    convert D using 1
    dsimp [u]
    field_simp [hf0 z hz,hg0 z hz]
  have K := circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR
    (fun z hz => (H z hz).hasDerivWithinAt)
  have IQ (F : ℂ→ℂ) (hF : AnalyticOnNhd ℂ F (sphere c R)) (h₀ : ∀ z∈sphere c R, F z≠0) :
      CircleIntegrable (fun z => deriv F z/F z) c R :=
    ((hF.deriv.continuousOn).div hF.continuousOn h₀).circleIntegrable hR
  rw [circleIntegral.integral_sub (IQ g hg hg0) (IQ f hf hf0)] at K
  exact sub_eq_zero.mp K

#print axioms log_derivative_difference_on_circle
end MZPoleCluster
