import NeutralFrohlichActualLongSpatialProfile

/-! The literal center derivative of the scaled long field, at
every regular point and thus a.e. in the actual field coordinate. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace NeutralFrohlichGram

lemma fixed_long_literal_unit (z:PhysSpace):fixedRadialLong z=
    coulombPrefactor*((1-actualUnitCutoff (‖z‖^2))*(‖z‖^2)⁻¹-
        2*deriv actualUnitCutoff (‖z‖^2)) := by
  unfold fixedRadialLong unitRadialLong unitRadialShort physicalCoulombField coulombPrefactor
  rw [sub_zero]
  ring

theorem actual_fixed_long_directional_along (z v:PhysSpace) (hz:z≠0)
    (ha:‖z‖^2≠cutoffA) (hb:‖z‖^2≠cutoffB):
    HasDerivAt (fun t:ℝ=>fixedRadialLong (z+t • v))
      (coulombPrefactor*(-2*deriv actualUnitCutoff (‖z‖^2)*(‖z‖^2)⁻¹-
        2*(1-actualUnitCutoff (‖z‖^2))*((‖z‖^2)⁻¹)^2-4*cutoffSecond (‖z‖^2))*⟪z,v⟫) 0 := by
  let s (t:ℝ):=‖z+t • v‖^2
  have hp:HasDerivAt (fun t:ℝ=>z+t • v) v 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have hn:HasDerivAt s (2*⟪z,v⟫) 0:=by simpa [s] using hp.norm_sq
  have hs: s 0=‖z‖^2:=by simp [s]
  have hz2:s 0≠0:=by rw [hs];exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hχ:HasDerivAt (actualUnitCutoff ∘ s) (deriv actualUnitCutoff (‖z‖^2)*(2*⟪z,v⟫)) 0:=by
    simpa only [hs] using ((actual_unit_cutoff_contDiff.differentiable le_rfl (s 0)).hasDerivAt.comp 0 hn)
  have hd:HasDerivAt (deriv actualUnitCutoff ∘ s) (cutoffSecond (‖z‖^2)*(2*⟪z,v⟫)) 0:=by
    simpa only [hs] using ((actual_cutoff_second_derivative_of_regular (s 0) (by simpa only [hs] using ha)
      (by simpa only [hs] using hb)).comp 0 hn)
  have hi := hn.inv hz2
  have h := (((hχ.const_sub 1).mul hi).sub (hd.const_mul 2)).const_mul coulombPrefactor
  convert h using 1
  · ext t
    rw [fixed_long_literal_unit]
    rfl
  · simp only [Function.comp_apply,hs,Pi.inv_apply,inv_pow]
    ring

theorem actual_fixed_long_center_hasDerivAt (R:ℝ) (hR:0<R) (a y:PhysSpace) (l:Fin 3)
    (hya:y≠a) (ha:‖y-a‖^2/R^2≠cutoffA) (hb:‖y-a‖^2/R^2≠cutoffB):
    HasDerivAt (fun t:ℝ=>scaledShortProfile R ((R⁻¹)^2) fixedRadialLong (a+t • physBasis l) y)
      (-scaledShortProfile R ((R⁻¹)^3) (fixedLongSpatial l) a y) 0 := by
  let z:=R⁻¹ • (y-a)
  let v:=-(R⁻¹) • physBasis l
  have hz:z≠0:=by
    unfold z
    exact smul_ne_zero (inv_ne_zero hR.ne') (sub_ne_zero.mpr hya)
  have hsz:‖z‖^2=‖y-a‖^2/R^2:=by
    unfold z
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le)]
    field_simp [hR.ne']
  have he (t:ℝ):R⁻¹ • (y-(a+t • physBasis l))=z+t • v := by
    unfold z v
    rw [←sub_sub,smul_sub,smul_smul,smul_smul,mul_neg]
    simp only [neg_smul]
    rw [mul_comm R⁻¹ t]
    abel
  have hd:=((actual_fixed_long_directional_along z v hz (by simpa only [hsz] using ha)
    (by simpa only [hsz] using hb)).const_mul ((R⁻¹)^2))
  convert hd using 1
  · ext t
    unfold scaledShortProfile
    rw [he]
  · unfold scaledShortProfile fixedLongSpatial
    change -((R⁻¹)^3*(coulombPrefactor*(-2*deriv actualUnitCutoff (‖z‖^2)*(‖z‖^2)⁻¹-
      2*(1-actualUnitCutoff (‖z‖^2))*((‖z‖^2)⁻¹)^2-4*cutoffSecond (‖z‖^2))*⟪physBasis l,z⟫))=_
    unfold v z
    simp only [real_inner_smul_right,real_inner_smul_left]
    rw [real_inner_comm (y-a) (physBasis l)]
    ring

theorem actual_fixed_long_center_derivative_ae (R:ℝ) (hR:0<R) (a:PhysSpace) (l:Fin 3):
    ∀ᵐ y:PhysSpace ∂volume,HasDerivAt (fun t:ℝ=>scaledShortProfile R ((R⁻¹)^2) fixedRadialLong (a+t • physBasis l) y)
      (-scaledShortProfile R ((R⁻¹)^3) (fixedLongSpatial l) a y) 0 := by
  have hnull(r:ℝ)(hr:0≤r):volume {y:PhysSpace|‖y-a‖^2/R^2=r}=0 :=
    measure_mono_null (actual_radius_value_sphere_subset R r hR hr a) (Measure.addHaar_sphere volume a _)
  have ha:∀ᵐ y:PhysSpace ∂volume,‖y-a‖^2/R^2≠cutoffA := by rw [ae_iff];simpa using hnull cutoffA (by norm_num [cutoffA])
  have hb:∀ᵐ y:PhysSpace ∂volume,‖y-a‖^2/R^2≠cutoffB := by rw [ae_iff];simpa using hnull cutoffB (by norm_num [cutoffB])
  have hn:∀ᵐ y:PhysSpace ∂volume,y≠a := by rw [ae_iff];simp
  filter_upwards [ha,hb,hn] with y ha hb hn
  exact actual_fixed_long_center_hasDerivAt R hR a y l hn ha hb

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_fixed_long_directional_along
#print axioms NeutralFrohlichGram.actual_fixed_long_center_hasDerivAt
#print axioms NeutralFrohlichGram.actual_fixed_long_center_derivative_ae
