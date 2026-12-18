import WassersteinHermiteLeadingDraft
import WassersteinHermiteFundamentalCurlDraft

noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem dual_deriv_formula (p : ℝ) (V : E → E) (DV : E →L[ℝ] E)
    (x u : E) (hV : HasFDerivAt V DV x) (hne : V x≠0) :
    fderiv ℝ (dualField p V) x u =
      (‖V x‖^2)^((p-2)/2) • DV u +
      ((p-2)*(‖V x‖^2)^((p-2)/2-1)*inner ℝ (V x) (DV u)) • V x := by
  have hd := (hV.norm_sq.rpow_const (p:=(p-2)/2)
    (.inl (pow_ne_zero _ (norm_ne_zero_iff.mpr hne)))).smul hV
  have he : ((fun y=> (‖V y‖^2)^((p-2)/2)) • V) = dualField p V := by
    funext y
    unfold dualField
    change (‖V y‖^2)^((p-2)/2) • V y = ‖V y‖^(p-2) • V y
    congr 1
    rw [← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  rw [he] at hd
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,innerSL_apply,smul_eq_mul]
  congr 2
  ring

theorem centered_wedge_from_dual_curl [CompleteSpace E] (p : ℝ) (hp : 2<p)
    (K : CubicTensor E) (tr : E)
    (hc : ∀ x u v, K.hermiteField tr x≠0 →
      inner ℝ (fderiv ℝ (dualField p (K.hermiteField tr)) x u) v =
      inner ℝ (fderiv ℝ (dualField p (K.hermiteField tr)) x v) u) :
    ∀ x u v,
      inner ℝ (K.hermiteField tr x) (K.bilin x u) * inner ℝ (K.hermiteField tr x) v =
      inner ℝ (K.hermiteField tr x) (K.bilin x v) * inner ℝ (K.hermiteField tr x) u := by
  intro x u v
  by_cases h : K.hermiteField tr x=0
  · simp [h]
  have hne := (K.hermiteField_deriv tr x)
  have hh := hc x u v h
  rw [dual_deriv_formula p _ _ x u hne h,dual_deriv_formula p _ _ x v hne h] at hh
  simp only [ContinuousLinearMap.smul_apply,K.leftMap_apply,inner_add_left,
    real_inner_smul_left,real_inner_smul_right] at hh
  rw [K.inner_bilin x u v,K.inner_bilin x v u, K.symm23 x u v] at hh
  have hc0 : (p-2)*(‖K.hermiteField tr x‖^2)^((p-2)/2-1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hp.ne')
      (Real.rpow_pos_of_pos (pow_pos (norm_pos_iff.mpr h) _) _).ne'
  apply mul_left_cancel₀ hc0
  linear_combination 3 * hh

#print axioms centered_wedge_from_dual_curl
end WassersteinHermite
