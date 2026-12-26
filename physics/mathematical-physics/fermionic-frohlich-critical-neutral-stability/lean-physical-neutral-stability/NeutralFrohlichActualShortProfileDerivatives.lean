import NeutralFrohlichActualScalarCancellation

/-! Actual pointwise radius derivatives of the scaled short h and
long L profiles. Unit radial profiles are differentiable at the
point in question; the singular center and weak derivative across
it are not asserted here. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace NeutralFrohlichGram

def scaledProfilePoint (R : ℝ) (x y : PhysSpace) : PhysSpace :=
  R⁻¹ • (y-x)

theorem actual_scaled_point_hasDerivAt (R : ℝ) (hR:0<R) (x y : PhysSpace) :
    HasDerivAt (fun r : ℝ=>scaledProfilePoint r x y)
      ((-(R⁻¹)^2) • (y-x)) R := by
  have h := ((hasDerivAt_id R).inv hR.ne').smul_const (y-x)
  convert h using 2
  simp only [id_eq,inv_pow,neg_div,one_div]

theorem actual_scaled_h_radius_derivative (R : ℝ) (hR : 0<R)
    (f : PhysSpace→ℝ) (x y : PhysSpace)
    (D : PhysSpace→L[ℝ] ℝ) (hf : HasFDerivAt f D (scaledProfilePoint R x y)) :
    HasDerivAt (fun r : ℝ=>scaledShortProfile r r⁻¹ f x y)
      (-(R⁻¹)^2*(f (scaledProfilePoint R x y)+D (scaledProfilePoint R x y))) R := by
  have hA : HasDerivAt (fun r : ℝ=>r⁻¹) (-(R⁻¹)^2) R := by
    convert (hasDerivAt_id R).inv hR.ne' using 1
    simp only [id_eq,inv_pow,neg_div,one_div]
  have hB : HasDerivAt (fun r : ℝ=>f (scaledProfilePoint r x y)) (D ((-(R⁻¹)^2) • (y-x))) R :=
    HasFDerivAt.comp_hasDerivAt R hf (actual_scaled_point_hasDerivAt R hR x y)
  have h := hA.mul hB
  convert h using 1
  simp only [Function.comp_apply,scaledProfilePoint,map_smul,smul_eq_mul]
  ring

theorem actual_scaled_L_radius_derivative (R : ℝ) (hR : 0<R)
    (f : PhysSpace→ℝ) (x y : PhysSpace)
    (D : PhysSpace→L[ℝ] ℝ) (hf : HasFDerivAt f D (scaledProfilePoint R x y)) :
    HasDerivAt (fun r : ℝ=>scaledShortProfile r ((r⁻¹)^2) f x y)
      (-(R⁻¹)^3*(2*f (scaledProfilePoint R x y)+D (scaledProfilePoint R x y))) R := by
  have hA : HasDerivAt (fun r : ℝ=>r⁻¹) (-(R⁻¹)^2) R := by
    convert (hasDerivAt_id R).inv hR.ne' using 1
    simp only [id_eq,inv_pow,neg_div,one_div]
  have hB : HasDerivAt (fun r : ℝ=>f (scaledProfilePoint r x y)) (D ((-(R⁻¹)^2) • (y-x))) R :=
    HasFDerivAt.comp_hasDerivAt R hf (actual_scaled_point_hasDerivAt R hR x y)
  have h := (hA.pow 2).mul hB
  convert h using 1
  simp only [Function.comp_apply,scaledProfilePoint,map_smul,smul_eq_mul,Pi.pow_apply]
  norm_num
  <;> ring

theorem actual_scaled_profile_support (R c : ℝ) (hR : 0<R)
    (f : PhysSpace→ℝ) (hf : ∀ z,1≤‖z‖→f z=0) (x y : PhysSpace)
    (hy : y∉Metric.ball x R) :
    scaledShortProfile R c f x y=0 := by
  have hd : R≤‖y-x‖ := by simpa [Metric.mem_ball,dist_eq_norm] using hy
  have hz : 1≤‖scaledProfilePoint R x y‖ := by
    unfold scaledProfilePoint
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le),←div_eq_inv_mul]
    exact (le_div_iff₀ hR).2 (by simpa using hd)
  change c*f (scaledProfilePoint R x y)=0
  rw [hf _ hz,mul_zero]

theorem actual_scaled_L_radius_derivative_exterior (R θ c : ℝ) (hR : 0<R)
    (hθ : 0<θ) (hθ1 : θ<1) (f : PhysSpace→ℝ)
    (hf : ∀ z,θ≤‖z‖→f z=c/(‖z‖^2)) (x y : PhysSpace)
    (hy : y∉Metric.ball x R) :
    HasDerivAt (fun r : ℝ=>scaledShortProfile r ((r⁻¹)^2) f x y) 0 R := by
  have hd : R≤‖y-x‖ := by simpa [Metric.mem_ball,dist_eq_norm] using hy
  have hdn : 0<‖y-x‖ := hR.trans_le hd
  have hh : R<‖y-x‖/θ := (lt_div_iff₀ hθ).2 ((mul_lt_of_lt_one_right hR hθ1).trans_le hd)
  have hE : (fun r : ℝ=>scaledShortProfile r ((r⁻¹)^2) f x y) =ᶠ[𝓝 R]
      (fun _=>c/(‖y-x‖^2)) := by
    filter_upwards [lt_mem_nhds hR,gt_mem_nhds hh] with r hr hr2
    have hz : θ≤‖scaledProfilePoint r x y‖ := by
      unfold scaledProfilePoint
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le),←div_eq_inv_mul]
      apply (le_div_iff₀ hr).2
      linarith only [(lt_div_iff₀ hθ).1 hr2]
    change (r⁻¹)^2*f (scaledProfilePoint r x y)=_
    rw [hf _ hz]
    unfold scaledProfilePoint
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)]
    field_simp [hr.ne',hdn.ne']
  exact (hasDerivAt_const R (c/(‖y-x‖^2))).congr_of_eventuallyEq hE

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_scaled_point_hasDerivAt
#print axioms NeutralFrohlichGram.actual_scaled_h_radius_derivative
#print axioms NeutralFrohlichGram.actual_scaled_L_radius_derivative
#print axioms NeutralFrohlichGram.actual_scaled_profile_support
#print axioms NeutralFrohlichGram.actual_scaled_L_radius_derivative_exterior
