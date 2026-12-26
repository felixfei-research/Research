import NeutralFrohlichActualUnitRadialVectors

/-! The radius derivative of the literal physical unit short vector,
including the singular-center convention (the component there is zero
for every positive radius). No asserted derivative profile remains. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace NeutralFrohlichGram

lemma actual_scaled_H_literal (χ:ℝ→ℝ) (l:Fin 3) (R:ℝ) (hR:0<R) (a y:PhysSpace) :
    scaledShortProfile R R⁻¹ (unitRadialH χ l) a y =
      coulombPrefactor*χ (‖y-a‖^2/(R^2))*⟪physBasis l,y-a⟫*(‖y-a‖^2)⁻¹ := by
  unfold scaledShortProfile unitRadialH
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le),real_inner_smul_right]
  have he : (R⁻¹*‖y-a‖)^2=‖y-a‖^2/R^2 := by field_simp [hR.ne']
  rw [he]
  by_cases hy:‖y-a‖=0
  · simp [hy]
  · field_simp [hR.ne',hy]

theorem actual_radial_H_radius_derivative (χ:ℝ→ℝ) (hχ:ContDiff ℝ 1 χ) (l:Fin 3)
    (R:ℝ) (hR:0<R) (a y:PhysSpace) :
    HasDerivAt (fun r=>scaledShortProfile r r⁻¹ (unitRadialH χ l) a y)
      (scaledShortProfile R ((R⁻¹)^2) (unitRadialD χ l) a y) R := by
  by_cases hy:‖y-a‖=0
  · have he:y-a=0:=norm_eq_zero.mp hy
    have hE:(fun r=>scaledShortProfile r r⁻¹ (unitRadialH χ l) a y)=(fun _ : ℝ=>0) := by
      funext r
      simp [scaledShortProfile,unitRadialH,he]
    rw [hE]
    simpa [scaledShortProfile,unitRadialD,he] using (hasDerivAt_const R (0:ℝ))
  have hb:HasDerivAt (fun r:ℝ=>‖y-a‖^2/r^2) (-2*‖y-a‖^2/R^3) R := by
    have h:=(((hasDerivAt_id R).pow 2).inv (pow_ne_zero 2 hR.ne')).const_mul (‖y-a‖^2)
    convert h using 1
    simp only [id_eq,Nat.cast_ofNat,Pi.pow_apply]
    field_simp [hR.ne']
    <;> ring
  have hq := (hχ.differentiable le_rfl (‖y-a‖^2/R^2)).hasDerivAt.comp R hb
  have hF := (((hq.const_mul coulombPrefactor).mul_const ⟪physBasis l,y-a⟫).mul_const (‖y-a‖^2)⁻¹)
  have hF' : HasDerivAt (fun r=>coulombPrefactor*χ (‖y-a‖^2/r^2)*
      ⟪physBasis l,y-a⟫*(‖y-a‖^2)⁻¹)
      (coulombPrefactor*(deriv χ (‖y-a‖^2/R^2)*(-2*‖y-a‖^2/R^3))*
        ⟪physBasis l,y-a⟫*(‖y-a‖^2)⁻¹) R := hF
  have hEq : (fun r=>scaledShortProfile r r⁻¹ (unitRadialH χ l) a y) =ᶠ[𝓝 R]
      (fun r=>coulombPrefactor*χ (‖y-a‖^2/r^2)*⟪physBasis l,y-a⟫*(‖y-a‖^2)⁻¹) :=
    (lt_mem_nhds hR).mono fun r hr=>actual_scaled_H_literal χ l r hr a y
  convert hF'.congr_of_eventuallyEq hEq using 1
  unfold scaledShortProfile unitRadialD
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le),real_inner_smul_right]
  have he : (R⁻¹*‖y-a‖)^2=‖y-a‖^2/R^2 := by field_simp [hR.ne']
  rw [he]
  field_simp [hR.ne',hy]
  <;> ring

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_scaled_H_literal
#print axioms NeutralFrohlichGram.actual_radial_H_radius_derivative
