import NeutralFrohlichActualParticleRelativeMain

/-! Literal physical Lebesgue dilation and translation for the unit
short-field profiles in (3.1). Their unit-integrability/radial
construction remains separate from the exact scaling. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram

def scaledShortProfile (R a0 : ℝ) (f : PhysSpace→ℝ) (x : PhysSpace) : PhysSpace→ℝ :=
  fun y=>a0*f (R⁻¹ • (y-x))

theorem translated_physical_scale_integral (R : ℝ) (hR : 0<R)
    (f : PhysSpace→ℝ) (x : PhysSpace) :
    (∫ y, f (R⁻¹ • (y-x))) = R^3*∫ y,f y := by
  have hh := integral_sub_right_eq_self (μ:=volume) (fun y : PhysSpace=>f (R⁻¹ • y)) x
  rw [hh]
  have h := Measure.integral_comp_smul_of_nonneg (μ:=volume) f R⁻¹ (hR:=inv_nonneg.mpr hR.le)
  have hdim : Module.finrank ℝ PhysSpace=3 := by simp [PhysSpace]
  rw [hdim,smul_eq_mul,inv_pow,inv_inv] at h
  exact h

theorem translated_physical_scale_integrable (R : ℝ) (hR : 0<R)
    (f : PhysSpace→ℝ) (hf : Integrable f volume) (x : PhysSpace) :
    Integrable (fun y=>f (R⁻¹ • (y-x))) volume :=
  ((integrable_comp_smul_iff volume _ (inv_ne_zero hR.ne')).2 hf).comp_sub_right x

theorem actual_scaled_profile_sq_integral (R c : ℝ) (hR : 0<R)
    (f : PhysSpace→ℝ) (x : PhysSpace) :
    (∫ y,‖scaledShortProfile R c f x y‖^2) =
      c^2*R^3*(∫ y,‖f y‖^2) := by
  simp only [scaledShortProfile,Real.norm_eq_abs,sq_abs,mul_pow]
  rw [integral_const_mul,translated_physical_scale_integral R hR (fun y=>f y^2) x]
  ring

theorem actual_scaled_profile_sq_integrable (R c : ℝ) (hR : 0<R)
    (f : PhysSpace→ℝ) (hf : Integrable (fun y=>‖f y‖^2) volume) (x : PhysSpace) :
    Integrable (fun y=>‖scaledShortProfile R c f x y‖^2) volume := by
  have h := (translated_physical_scale_integrable R hR (fun y=>‖f y‖^2) hf x).const_mul (c^2)
  apply h.congr
  exact Eventually.of_forall fun y=>by simp [scaledShortProfile,Real.norm_eq_abs,mul_pow]

theorem actual_scaled_profile_pair_integral (R c d : ℝ) (hR : 0<R)
    (f k : PhysSpace→ℝ) (x : PhysSpace) :
    (∫ y,scaledShortProfile R c f x y*scaledShortProfile R d k x y) =
      c*d*R^3*(∫ y,f y*k y) := by
  have hh : (fun y=>scaledShortProfile R c f x y*scaledShortProfile R d k x y) =
      fun y=>(c*d)*(f (R⁻¹ • (y-x))*k (R⁻¹ • (y-x))) := by
    funext y
    unfold scaledShortProfile
    ring
  rw [hh,integral_const_mul,translated_physical_scale_integral R hR (fun y=>f y*k y) x]
  ring

theorem actual_short_h_trace_scale (R : ℝ) (hR : 0<R)
    (h : Fin 3→PhysSpace→ℝ) (x : PhysSpace) :
    (∑ l,∫ y,‖scaledShortProfile R R⁻¹ (h l) x y‖^2) =
      R*∑ l,∫ y,‖h l y‖^2 := by
  simp_rw [actual_scaled_profile_sq_integral R R⁻¹ hR]
  have he : (R⁻¹)^2*R^3=R:=by field_simp [hR.ne']
  simp_rw [he,Finset.mul_sum]

theorem actual_short_L_sq_scale (R : ℝ) (hR : 0<R)
    (L : PhysSpace→ℝ) (x : PhysSpace) :
    (∫ y,‖scaledShortProfile R ((R⁻¹)^2) L x y‖^2)=R⁻¹*(∫ y,‖L y‖^2) := by
  rw [actual_scaled_profile_sq_integral R ((R⁻¹)^2) hR]
  have he : ((R⁻¹)^2)^2*R^3=R⁻¹:=by field_simp [hR.ne']
  rw [he]

theorem actual_short_L_derivative_sq_scale (R : ℝ) (hR : 0<R)
    (D : PhysSpace→ℝ) (x : PhysSpace) :
    (∫ y,‖scaledShortProfile R ((R⁻¹)^3) D x y‖^2)=(R⁻¹)^3*(∫ y,‖D y‖^2) := by
  rw [actual_scaled_profile_sq_integral R ((R⁻¹)^3) hR]
  have he : ((R⁻¹)^3)^2*R^3=(R⁻¹)^3:=by field_simp [hR.ne'] <;> ring
  rw [he]

theorem actual_short_self_pair_scale (R : ℝ) (hR : 0<R)
    (f L : PhysSpace→ℝ) (x : PhysSpace) :
    (∫ y,scaledShortProfile R ((R⁻¹)^2) f x y*scaledShortProfile R ((R⁻¹)^2) L x y) =
      R⁻¹*(∫ y,f y*L y) := by
  rw [actual_scaled_profile_pair_integral R ((R⁻¹)^2) ((R⁻¹)^2) hR]
  have he : (R⁻¹)^2*(R⁻¹)^2*R^3=R⁻¹:=by field_simp [hR.ne']
  rw [he]

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.translated_physical_scale_integral
#print axioms NeutralFrohlichGram.translated_physical_scale_integrable
#print axioms NeutralFrohlichGram.actual_scaled_profile_sq_integral
#print axioms NeutralFrohlichGram.actual_scaled_profile_sq_integrable
#print axioms NeutralFrohlichGram.actual_scaled_profile_pair_integral
#print axioms NeutralFrohlichGram.actual_short_h_trace_scale
#print axioms NeutralFrohlichGram.actual_short_L_sq_scale
#print axioms NeutralFrohlichGram.actual_short_L_derivative_sq_scale
#print axioms NeutralFrohlichGram.actual_short_self_pair_scale
