import NeutralFrohlichActualLongDerivativePairing

/-! True combined pointwise derivative for varying positive radius
and a centre moving with any scalar multiple of a coordinate unit
vector. The scalar pairing in the previous module is therefore
the actual derivative expression, at all regular radii/field points. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace NeutralFrohlichGram

theorem actual_fixed_long_path_derivative (zfun:ℝ→PhysSpace) (z v:PhysSpace)
    (hz:z≠0) (h0:zfun 0=z) (hv:HasDerivAt zfun v 0)
    (ha:‖z‖^2≠cutoffA) (hb:‖z‖^2≠cutoffB):
    HasDerivAt (fixedRadialLong ∘ zfun)
      (coulombPrefactor*(-2*deriv actualUnitCutoff (‖z‖^2)*(‖z‖^2)⁻¹-
        2*(1-actualUnitCutoff (‖z‖^2))*((‖z‖^2)⁻¹)^2-4*cutoffSecond (‖z‖^2))*⟪z,v⟫) 0 := by
  let s (t:ℝ):=‖zfun t‖^2
  have hs:s 0=‖z‖^2:=by simp [s,h0]
  have hn:HasDerivAt s (2*⟪z,v⟫) 0:=by simpa [s,h0] using hv.norm_sq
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
    rw [Function.comp_apply,fixed_long_literal_unit]
    rfl
  · simp only [Function.comp_apply,hs,Pi.inv_apply,inv_pow]
    ring

theorem actual_moving_long_coordinate_derivative (r:ℝ→ℝ) (R u c:ℝ) (hR:0<R)
    (hr0:r 0=R) (hr:HasDerivAt r u 0)
    (a y:PhysSpace) (l:Fin 3) (hya:y≠a) (ha:‖y-a‖^2/R^2≠cutoffA) (hb:‖y-a‖^2/R^2≠cutoffB):
    HasDerivAt (fun t:ℝ=>scaledShortProfile (r t) (((r t)⁻¹)^2) fixedRadialLong (a+(c*t) • physBasis l) y)
      (-c*scaledShortProfile R ((R⁻¹)^3) (fixedLongSpatial l) a y+
        u*scaledShortProfile R ((R⁻¹)^3) fixedRadialLongDerivative a y) 0 := by
  let z:=R⁻¹ • (y-a)
  let zfun (t:ℝ):= (r t)⁻¹ • (y-(a+(c*t) • physBasis l))
  let v:=(-u/(R^2)) • (y-a) + R⁻¹ • (-c • physBasis l)
  have hz:z≠0:=by unfold z;exact smul_ne_zero (inv_ne_zero hR.ne') (sub_ne_zero.mpr hya)
  have hsz:‖z‖^2=‖y-a‖^2/R^2:=by
    unfold z
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le)]
    field_simp [hR.ne']
  have hz0:zfun 0=z:=by simp [zfun,z,hr0]
  have hri:=hr.inv (by simpa [hr0] using hR.ne')
  have hInv:HasDerivAt (fun t=>(r t)⁻¹) (-u/R^2) 0:=by simpa [hr0] using hri
  have hc : HasDerivAt (fun t:ℝ=>a+(c*t) • physBasis l) (c • physBasis l) 0:=by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul c).smul_const (physBasis l)).const_add a
  have hy:=hc.const_sub y
  have hv:HasDerivAt zfun v 0:=by
    have h:=hInv.smul hy
    simpa [zfun,v,hr0,neg_smul,add_comm] using h
  have hL:=actual_fixed_long_path_derivative zfun z v hz hz0 hv (by simpa only [hsz] using ha) (by simpa only [hsz] using hb)
  have h := (hInv.pow 2).mul hL
  convert h using 1
  have hz2:‖z‖^2≠0:=pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hzH:⟪z,z⟫=‖z‖^2:=real_inner_self_eq_norm_sq _
  have he:y-a=R • z:=by unfold z;rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
  have hA : (-u/R^2) • (y-a) = (-u/R) • z := calc
    _ = (-u/R^2) • (R • z) := congrArg (fun w:PhysSpace=>(-u/R^2) • w) he
    _ = (-u/R) • z := by
      rw [smul_smul]
      exact congrArg (fun s:ℝ=>s • z) (by field_simp [hR.ne'])
  have hB : R⁻¹ • (-c • physBasis l) = (-c/R) • physBasis l := by
    rw [smul_smul]
    exact congrArg (fun s:ℝ=>s • physBasis l) (by ring)
  have hv' : v=(-u/R) • z + (-c/R) • physBasis l := congrArg₂ (·+·) hA hB
  unfold scaledShortProfile fixedLongSpatial fixedRadialLongDerivative
  change -c*((R⁻¹)^3*(coulombPrefactor*(-2*deriv actualUnitCutoff (‖z‖^2)*(‖z‖^2)⁻¹-
    2*(1-actualUnitCutoff (‖z‖^2))*((‖z‖^2)⁻¹)^2-4*cutoffSecond (‖z‖^2))*⟪physBasis l,z⟫))+
      u*((R⁻¹)^3*(coulombPrefactor*(6*deriv actualUnitCutoff (‖z‖^2)+4*‖z‖^2*cutoffSecond (‖z‖^2))))=_
  simp only [hr0,hz0,Function.comp_apply,Nat.cast_ofNat,Pi.pow_apply,Nat.reduceSub,pow_one]
  rw [fixed_long_literal_unit,hv',inner_add_right]
  simp only [real_inner_smul_right,hzH]
  rw [real_inner_comm z (physBasis l)]
  field_simp [hR.ne',hz2]
  <;> ring

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_fixed_long_path_derivative
#print axioms NeutralFrohlichGram.actual_moving_long_coordinate_derivative
