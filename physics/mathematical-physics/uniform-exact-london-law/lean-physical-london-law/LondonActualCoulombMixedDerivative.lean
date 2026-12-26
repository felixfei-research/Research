import LondonActualCorrelatedFullCrossMain
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def londonCoulombMixed2 (x z v:E):ℝ:=
  3*⟪v,x⟫_ℝ*⟪v,z⟫_ℝ*(‖v‖^2:ℝ)^(-5/2:ℝ)-⟪z,x⟫_ℝ*(‖v‖^2:ℝ)^(-3/2:ℝ)

def londonCoulombMixed3 (x z w v:E):ℝ:=
  3*⟪w,x⟫_ℝ*⟪v,z⟫_ℝ*(‖v‖^2:ℝ)^(-5/2:ℝ)
  +3*⟪v,x⟫_ℝ*⟪w,z⟫_ℝ*(‖v‖^2:ℝ)^(-5/2:ℝ)
  -15*⟪v,x⟫_ℝ*⟪v,z⟫_ℝ*⟪v,w⟫_ℝ*(‖v‖^2:ℝ)^(-7/2:ℝ)
  +3*⟪z,x⟫_ℝ*⟪v,w⟫_ℝ*(‖v‖^2:ℝ)^(-5/2:ℝ)

/-- Mixed Hessian entry of the actual Coulomb inverse distance. -/
theorem actual_london_coulomb_mixed2_deriv (a x z:E)(t:ℝ)(hn:a+t•z≠0):
    HasDerivAt (fun t:ℝ=>londonCoulombDirectional1 x (a+t•z)) (londonCoulombMixed2 x z (a+t•z)) t:=by
  have H1:=(actual_london_affine_inner_deriv a z x t).neg
  have H2:=actual_london_affine_norm_rpow_deriv a z t (-3/2) hn
  unfold londonCoulombDirectional1 londonCoulombMixed2
  convert H1.mul H2 using 1
  norm_num
  ring

theorem actual_london_coulomb_mixed3_deriv (a x z w:E)(t:ℝ)(hn:a+t•w≠0):
    HasDerivAt (fun t:ℝ=>londonCoulombMixed2 x z (a+t•w)) (londonCoulombMixed3 x z w (a+t•w)) t:=by
  have Hx:=actual_london_affine_inner_deriv a w x t
  have Hz:=actual_london_affine_inner_deriv a w z t
  have H5:=actual_london_affine_norm_rpow_deriv a w t (-5/2) hn
  have H3:=(actual_london_affine_norm_rpow_deriv a w t (-3/2) hn).const_mul ⟪z,x⟫_ℝ
  unfold londonCoulombMixed2 londonCoulombMixed3
  convert (((Hx.const_mul 3).mul Hz).mul H5).sub H3 using 1
  norm_num
  ring

/-- Explicit uniform bound of the third mixed derivative, from its
four actual terms and the physical Cauchy-Schwarz inequality. -/
theorem actual_london_coulomb_mixed3_bound (v x z w:E)(hn:v≠0):
    |londonCoulombMixed3 x z w v|≤24*‖x‖*‖z‖*‖w‖*(‖v‖^4)⁻¹:=by
  let q:=‖v‖
  let X:=‖x‖
  let Z:=‖z‖
  let W:=‖w‖
  let U:=X*Z*W*(q^4)⁻¹
  have hq:0<q:=norm_pos_iff.mpr hn
  have h5:(‖v‖^2:ℝ)^(-5/2:ℝ)=(q^5)⁻¹:=by
    rw [actual_london_normsq_rpow]; change q^(2*(-5/2:ℝ))=_; norm_num [Real.rpow_neg hq.le]
  have h7:(‖v‖^2:ℝ)^(-7/2:ℝ)=(q^7)⁻¹:=by
    rw [actual_london_normsq_rpow]; change q^(2*(-7/2:ℝ))=_; norm_num [Real.rpow_neg hq.le]
  have h1:|⟪w,x⟫_ℝ| * |⟪v,z⟫_ℝ| *(q^5)⁻¹≤U:=by
    calc
      _≤(W*X)*(q*Z)*(q^5)⁻¹:=by
        gcongr <;> apply abs_real_inner_le_norm
      _=U:=by unfold U; field_simp [hq.ne'] <;> ring
  have h2:|⟪v,x⟫_ℝ| * |⟪w,z⟫_ℝ| *(q^5)⁻¹≤U:=by
    calc
      _≤(q*X)*(W*Z)*(q^5)⁻¹:=by
        gcongr <;> apply abs_real_inner_le_norm
      _=U:=by unfold U; field_simp [hq.ne'] <;> ring
  have h3:|⟪v,x⟫_ℝ| * |⟪v,z⟫_ℝ| * |⟪v,w⟫_ℝ| *(q^7)⁻¹≤U:=by
    calc
      _≤(q*X)*(q*Z)*(q*W)*(q^7)⁻¹:=by
        gcongr <;> apply abs_real_inner_le_norm
      _=U:=by unfold U; field_simp [hq.ne'] <;> ring
  have h4:|⟪z,x⟫_ℝ| * |⟪v,w⟫_ℝ| *(q^5)⁻¹≤U:=by
    calc
      _≤(Z*X)*(q*W)*(q^5)⁻¹:=by
        gcongr <;> apply abs_real_inner_le_norm
      _=U:=by unfold U; field_simp [hq.ne'] <;> ring
  unfold londonCoulombMixed3
  rw [h5,h7]
  let u1:=3*⟪w,x⟫_ℝ*⟪v,z⟫_ℝ*(q^5)⁻¹
  let u2:=3*⟪v,x⟫_ℝ*⟪w,z⟫_ℝ*(q^5)⁻¹
  let u3:=15*⟪v,x⟫_ℝ*⟪v,z⟫_ℝ*⟪v,w⟫_ℝ*(q^7)⁻¹
  let u4:=3*⟪z,x⟫_ℝ*⟪v,w⟫_ℝ*(q^5)⁻¹
  change |u1+u2-u3+u4|≤24*X*Z*W*(q^4)⁻¹
  have H1:|u1|≤3*U:=by
    unfold u1
    simp only [abs_mul,abs_of_nonneg (by norm_num:0≤(3:ℝ)),abs_of_nonneg (by positivity:0≤(q^5)⁻¹)]
    nlinarith only [h1]
  have H2:|u2|≤3*U:=by
    unfold u2
    simp only [abs_mul,abs_of_nonneg (by norm_num:0≤(3:ℝ)),abs_of_nonneg (by positivity:0≤(q^5)⁻¹)]
    nlinarith only [h2]
  have H3:|u3|≤15*U:=by
    unfold u3
    simp only [abs_mul,abs_of_nonneg (by norm_num:0≤(15:ℝ)),abs_of_nonneg (by positivity:0≤(q^7)⁻¹)]
    nlinarith only [h3]
  have H4:|u4|≤3*U:=by
    unfold u4
    simp only [abs_mul,abs_of_nonneg (by norm_num:0≤(3:ℝ)),abs_of_nonneg (by positivity:0≤(q^5)⁻¹)]
    nlinarith only [h4]
  have hT:|u1+u2-u3+u4|≤|u1|+|u2|+|u3|+|u4|:=by
    calc
      _≤|u1+u2-u3|+|u4|:=abs_add_le _ _
      _≤(|u1+u2|+|u3|)+|u4|:=add_le_add_right (by simpa [sub_eq_add_neg] using abs_add_le (u1+u2) (-u3)) _
      _≤(|u1|+|u2|+|u3|)+|u4|:=by gcongr; exact abs_add_le _ _
  calc
    _≤24*U:=by linarith only [hT,H1,H2,H3,H4]
    _=_:=by unfold U; ring

#print axioms actual_london_coulomb_mixed2_deriv
#print axioms actual_london_coulomb_mixed3_deriv
#print axioms actual_london_coulomb_mixed3_bound
end
end LondonLower
