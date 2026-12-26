import NeutralFrohlichActualLongRadiusProfile

/-! Literal long radial radius derivative at every nonsingular
regular point, and hence a.e. in the physical field coordinate.
The two cutoff seams are explicitly removed as Haar-null spheres. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace NeutralFrohlichGram

lemma actual_scaled_L_literal (R:ℝ) (hR:0<R) (a y:PhysSpace):
    scaledShortProfile R ((R⁻¹)^2) fixedRadialLong a y =
      coulombPrefactor*((1-actualUnitCutoff (‖y-a‖^2/R^2))*(‖y-a‖^2)⁻¹-
        2*(R⁻¹)^2*deriv actualUnitCutoff (‖y-a‖^2/R^2)) := by
  unfold scaledShortProfile fixedRadialLong unitRadialLong unitRadialShort physicalCoulombField
  simp only [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le)]
  have he:(R⁻¹*‖y-a‖)^2=‖y-a‖^2/R^2:=by field_simp [hR.ne']
  rw [he]
  by_cases h:‖y-a‖=0
  · simp [h]
    unfold coulombPrefactor
    ring
  · unfold coulombPrefactor
    field_simp [hR.ne',h]
    <;> ring

theorem actual_fixed_long_radius_hasDerivAt (R:ℝ) (hR:0<R) (a y:PhysSpace) (hya:y≠a)
    (hs1:‖y-a‖^2/R^2≠cutoffA) (hs2:‖y-a‖^2/R^2≠cutoffB):
    HasDerivAt (fun r=>scaledShortProfile r ((r⁻¹)^2) fixedRadialLong a y)
      (scaledShortProfile R ((R⁻¹)^3) fixedRadialLongDerivative a y) R := by
  have hy:‖y-a‖≠0:=norm_ne_zero_iff.mpr (sub_ne_zero.mpr hya)
  let s (r:ℝ):=‖y-a‖^2/r^2
  have hb:HasDerivAt s (-2*‖y-a‖^2/R^3) R := by
    have h:=(((hasDerivAt_id R).pow 2).inv (pow_ne_zero 2 hR.ne')).const_mul (‖y-a‖^2)
    convert h using 1
    simp only [id_eq,Nat.cast_ofNat,Pi.pow_apply]
    field_simp [hR.ne']
    <;> ring
  have hχ := (actual_unit_cutoff_bump_derivative (s R)).comp R hb
  have hχ' := (actual_unit_cutoff_contDiff.differentiable le_rfl (s R)).hasDerivAt.comp R hb
  have hd := (actual_cutoff_second_derivative_of_regular (s R) hs1 hs2).comp R hb
  have hi := ((hasDerivAt_id R).inv hR.ne').pow 2
  have h := (((hχ'.const_sub 1).mul_const (‖y-a‖^2)⁻¹).sub ((hi.const_mul 2).mul hd)).const_mul coulombPrefactor
  have hE : (fun r=>scaledShortProfile r ((r⁻¹)^2) fixedRadialLong a y) =ᶠ[𝓝 R]
      (fun r=>coulombPrefactor*((1-actualUnitCutoff (s r))*(‖y-a‖^2)⁻¹-
        2*(r⁻¹)^2*deriv actualUnitCutoff (s r))) :=
    (lt_mem_nhds hR).mono fun r hr=>actual_scaled_L_literal r hr a y
  have hh := h.congr_of_eventuallyEq hE
  convert hh using 1
  unfold scaledShortProfile fixedRadialLongDerivative
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le)]
  have he:(R⁻¹*‖y-a‖)^2=‖y-a‖^2/R^2:=by field_simp [hR.ne']
  rw [he]
  simp only [s,id_eq,Nat.cast_ofNat,Function.comp_apply,Pi.pow_apply,Pi.inv_apply,inv_pow]
  field_simp [hR.ne',hy]
  <;> ring

lemma actual_radius_value_sphere_subset (R r:ℝ) (hR:0<R) (hr:0≤r) (a:PhysSpace) :
    {y:PhysSpace|‖y-a‖^2/R^2=r}⊆Metric.sphere a (R*Real.sqrt r) := by
  intro y hy
  rw [Metric.mem_sphere,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hR.le (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hr]
  exact (div_eq_iff (pow_ne_zero 2 hR.ne')).mp hy |>.trans (mul_comm _ _)

theorem actual_fixed_long_radius_derivative_ae (R:ℝ) (hR:0<R) (a:PhysSpace):
    ∀ᵐ y:PhysSpace ∂volume,HasDerivAt (fun r=>scaledShortProfile r ((r⁻¹)^2) fixedRadialLong a y)
      (scaledShortProfile R ((R⁻¹)^3) fixedRadialLongDerivative a y) R := by
  have hnull(r:ℝ)(hr:0≤r): volume {y:PhysSpace|‖y-a‖^2/R^2=r}=0 :=
    measure_mono_null (actual_radius_value_sphere_subset R r hR hr a) (Measure.addHaar_sphere volume a _)
  have ha:∀ᵐ y:PhysSpace ∂volume,‖y-a‖^2/R^2≠cutoffA := by
    rw [ae_iff]
    simpa using hnull cutoffA (by norm_num [cutoffA])
  have hb:∀ᵐ y:PhysSpace ∂volume,‖y-a‖^2/R^2≠cutoffB := by
    rw [ae_iff]
    simpa using hnull cutoffB (by norm_num [cutoffB])
  have hn:∀ᵐ y:PhysSpace ∂volume,y≠a := by rw [ae_iff];simp
  filter_upwards [ha,hb,hn] with y ha hb hn
  exact actual_fixed_long_radius_hasDerivAt R hR a y hn ha hb

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_scaled_L_literal
#print axioms NeutralFrohlichGram.actual_fixed_long_radius_hasDerivAt
#print axioms NeutralFrohlichGram.actual_fixed_long_radius_derivative_ae
