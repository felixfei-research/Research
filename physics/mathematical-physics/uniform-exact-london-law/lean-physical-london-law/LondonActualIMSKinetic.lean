import LondonActualIMSDerivative
import Mathlib.Analysis.InnerProductSpace.Basic

namespace LondonLower
noncomputable section
open scoped BigOperators RealInnerProductSpace
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma actual_ims_real_norm_expand (c d:ℝ) (v u:H):
    ‖c • v+d • u‖^2=c^2*‖v‖^2+d^2*‖u‖^2+(c*d)*(2*inner ℝ v u):=by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

/-- Literal pointwise IMS partition of squared directional derivative. -/
theorem actual_ims_coordinate_kinetic (χ d:I→J→ℝ)
    (hχ:∀i,∑ j,(χ i j)^2=1) (hd:∀i,∑ j,χ i j*d i j=0)
    (a:I)(v u:H):
    (∑ ν:I→J,‖imsProduct χ ν • v + imsPartial χ d a ν • u‖^2)=
      ‖v‖^2+(∑j,(d a j)^2)*‖u‖^2:=by
  simp_rw [actual_ims_real_norm_expand]
  simp only [Finset.sum_add_distrib,←Finset.sum_mul]
  rw [actual_ims_product_partition χ hχ,actual_ims_product_partial_sq χ d hχ,
      actual_ims_product_cross χ d hd]
  ring

/-- Actual derivative of each localized Hilbert-valued wave on a coordinate line. -/
theorem actual_ims_localized_line_derivative (χ d:I→J→ℝ)(f:J→ℝ→ℝ)(a:I)(ν:I→J)(t:ℝ)
    (hVal:∀j,f j t=χ a j) (hd:∀j,HasDerivAt (f j) (d a j) t)
    (ψ:ℝ→H)(v:H)(hψ:HasDerivAt ψ v t):
    HasDerivAt (fun u=>imsCoordinateLine χ f a ν u • ψ u)
      (imsProduct χ ν • v+imsPartial χ d a ν • ψ t) t:=by
  have h:=(actual_ims_partial_derivative χ d f a ν t hd).smul hψ
  rw [actual_ims_coordinate_line_value χ f a ν t hVal] at h
  simpa [add_comm] using h

/-- Potential/norm densities decompose without inter-assignment cross terms. -/
theorem actual_ims_localized_norm_partition (χ:I→J→ℝ)
    (hχ:∀i,∑ j,(χ i j)^2=1)(u:H):
    ∑ ν:I→J,‖imsProduct χ ν • u‖^2=‖u‖^2:=by
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,←Finset.sum_mul,
    actual_ims_product_partition χ hχ,one_mul]

#print axioms actual_ims_real_norm_expand
#print axioms actual_ims_coordinate_kinetic
#print axioms actual_ims_localized_line_derivative
#print axioms actual_ims_localized_norm_partition
end
end LondonLower
