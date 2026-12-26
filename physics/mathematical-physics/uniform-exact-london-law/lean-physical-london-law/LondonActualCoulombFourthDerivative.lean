import LondonActualCrossGroupBudget
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def londonCoulombRaw (v:E):ℝ:=(‖v‖^2:ℝ)^(-1/2:ℝ)
def londonCoulombDirectional1 (x v:E):ℝ:= -⟪v,x⟫_ℝ*(‖v‖^2:ℝ)^(-3/2:ℝ)
def londonCoulombDirectional2 (x v:E):ℝ:=
  3*⟪v,x⟫_ℝ^2*(‖v‖^2:ℝ)^(-5/2:ℝ)-‖x‖^2*(‖v‖^2:ℝ)^(-3/2:ℝ)
def londonCoulombDirectional3 (x z v:E):ℝ:=
  6*⟪v,x⟫_ℝ*⟪z,x⟫_ℝ*(‖v‖^2:ℝ)^(-5/2:ℝ)
    -15*⟪v,x⟫_ℝ^2*⟪v,z⟫_ℝ*(‖v‖^2:ℝ)^(-7/2:ℝ)
    +3*‖x‖^2*⟪v,z⟫_ℝ*(‖v‖^2:ℝ)^(-5/2:ℝ)
def londonCoulombDirectional4 (x z v:E):ℝ:=
  6*⟪z,x⟫_ℝ^2*(‖v‖^2:ℝ)^(-5/2:ℝ)
    -60*⟪v,x⟫_ℝ*⟪z,x⟫_ℝ*⟪v,z⟫_ℝ*(‖v‖^2:ℝ)^(-7/2:ℝ)
    -15*⟪v,x⟫_ℝ^2*‖z‖^2*(‖v‖^2:ℝ)^(-7/2:ℝ)
    +105*⟪v,x⟫_ℝ^2*⟪v,z⟫_ℝ^2*(‖v‖^2:ℝ)^(-9/2:ℝ)
    +3*‖x‖^2*‖z‖^2*(‖v‖^2:ℝ)^(-5/2:ℝ)
    -15*‖x‖^2*⟪v,z⟫_ℝ^2*(‖v‖^2:ℝ)^(-7/2:ℝ)

lemma actual_london_coulomb_raw_eq (v:E):londonCoulombRaw v=‖v‖⁻¹:=by
  unfold londonCoulombRaw
  rw [show ((-1:ℝ)/2)=-(1/2) by ring,Real.rpow_neg (sq_nonneg _),←Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _)]

lemma actual_london_affine_deriv (a z:E)(t:ℝ):
    HasDerivAt (fun t:ℝ=>a+t•z) z t:=by
  simpa only [one_smul] using (((hasDerivAt_id t).smul_const z).const_add a)

lemma actual_london_affine_inner_deriv (a z x:E)(t:ℝ):
    HasDerivAt (fun t:ℝ=>⟪a+t•z,x⟫_ℝ) ⟪z,x⟫_ℝ t:=by
  simpa only [inner_zero_right,zero_add] using (actual_london_affine_deriv a z t).inner ℝ (hasDerivAt_const t x)

lemma actual_london_affine_norm_rpow_deriv (a z:E)(t p:ℝ)(hn:a+t•z≠0):
    HasDerivAt (fun t:ℝ=>(‖a+t•z‖^2:ℝ)^p)
      ((2*⟪a+t•z,z⟫_ℝ)*p*(‖a+t•z‖^2:ℝ)^(p-1)) t:=by
  exact ((actual_london_affine_deriv a z t).norm_sq).rpow_const (Or.inl (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)))

/-- Actual first directional derivative of the physical Coulomb
kernel away from the singularity. -/
theorem actual_london_coulomb_directional1_deriv (a x:E)(t:ℝ)(hn:a+t•x≠0):
    HasDerivAt (fun t:ℝ=>londonCoulombRaw (a+t•x)) (londonCoulombDirectional1 x (a+t•x)) t:=by
  unfold londonCoulombRaw londonCoulombDirectional1
  convert actual_london_affine_norm_rpow_deriv a x t (-1/2) hn using 1
  norm_num; left; ring

theorem actual_london_coulomb_directional2_deriv (a x:E)(t:ℝ)(hn:a+t•x≠0):
    HasDerivAt (fun t:ℝ=>londonCoulombDirectional1 x (a+t•x)) (londonCoulombDirectional2 x (a+t•x)) t:=by
  have H1:=(actual_london_affine_inner_deriv a x x t).neg
  have H2:=actual_london_affine_norm_rpow_deriv a x t (-3/2) hn
  unfold londonCoulombDirectional1 londonCoulombDirectional2
  convert H1.mul H2 using 1
  norm_num [real_inner_self_eq_norm_sq]
  ring

theorem actual_london_coulomb_directional3_deriv (a x z:E)(t:ℝ)(hn:a+t•z≠0):
    HasDerivAt (fun t:ℝ=>londonCoulombDirectional2 x (a+t•z)) (londonCoulombDirectional3 x z (a+t•z)) t:=by
  have H1:=((actual_london_affine_inner_deriv a z x t).pow 2).const_mul 3
  have H2:=actual_london_affine_norm_rpow_deriv a z t (-5/2) hn
  have H3:=(actual_london_affine_norm_rpow_deriv a z t (-3/2) hn).const_mul (‖x‖^2)
  unfold londonCoulombDirectional2 londonCoulombDirectional3
  convert (H1.mul H2).sub H3 using 1
  norm_num
  ring

/-- Actual fourth mixed directional derivative of the inverse-distance
kernel: D_z² D_x². Explicit coefficient formula derived by Lean
differentiation, no fourth-derivative estimate assumed. -/
theorem actual_london_coulomb_directional4_deriv (a x z:E)(t:ℝ)(hn:a+t•z≠0):
    HasDerivAt (fun t:ℝ=>londonCoulombDirectional3 x z (a+t•z)) (londonCoulombDirectional4 x z (a+t•z)) t:=by
  have Hx:=actual_london_affine_inner_deriv a z x t
  have Hz:=actual_london_affine_inner_deriv a z z t
  have H5:=actual_london_affine_norm_rpow_deriv a z t (-5/2) hn
  have H7:=actual_london_affine_norm_rpow_deriv a z t (-7/2) hn
  have H1:=((Hx.const_mul 6).mul_const ⟪z,x⟫_ℝ).mul H5
  have H2:=(((Hx.pow 2).const_mul 15).mul Hz).mul H7
  have H3:=(Hz.const_mul (3*‖x‖^2)).mul H5
  unfold londonCoulombDirectional3 londonCoulombDirectional4
  convert (H1.sub H2).add H3 using 1
  norm_num [real_inner_self_eq_norm_sq]
  ring

lemma actual_london_normsq_rpow (v:E)(p:ℝ): (‖v‖^2:ℝ)^p=‖v‖^(2*p):=by
  rw [show ‖v‖^2=‖v‖^(2:ℝ) by norm_num,←Real.rpow_mul (norm_nonneg _)]

/-- Uniform absolute fourth mixed derivative bound derived directly
from its six actual terms and Cauchy-Schwarz. -/
theorem actual_london_coulomb_directional4_bound (v x z:E)(hn:v≠0):
    |londonCoulombDirectional4 x z v|≤204*‖x‖^2*‖z‖^2*(‖v‖^5)⁻¹:=by
  let q:=‖v‖
  let X:=‖x‖
  let Z:=‖z‖
  let A:=|⟪v,x⟫_ℝ|
  let B:=|⟪v,z⟫_ℝ|
  let C:=|⟪z,x⟫_ℝ|
  have hq:0<q:=norm_pos_iff.mpr hn
  have hX:0≤X:=norm_nonneg _
  have hZ:0≤Z:=norm_nonneg _
  have hA:0≤A:=abs_nonneg _
  have hB:0≤B:=abs_nonneg _
  have hC:0≤C:=abs_nonneg _
  have hAx:A≤q*X:=abs_real_inner_le_norm _ _
  have hBz:B≤q*Z:=abs_real_inner_le_norm _ _
  have hCx:C≤Z*X:=abs_real_inner_le_norm _ _
  have h5:(‖v‖^2:ℝ)^(-5/2:ℝ)=(q^5)⁻¹:=by rw [actual_london_normsq_rpow]; change q^(2*(-5/2:ℝ))=_; norm_num [Real.rpow_neg hq.le]
  have h7:(‖v‖^2:ℝ)^(-7/2:ℝ)=(q^7)⁻¹:=by rw [actual_london_normsq_rpow]; change q^(2*(-7/2:ℝ))=_; norm_num [Real.rpow_neg hq.le]
  have h9:(‖v‖^2:ℝ)^(-9/2:ℝ)=(q^9)⁻¹:=by rw [actual_london_normsq_rpow]; change q^(2*(-9/2:ℝ))=_; norm_num [Real.rpow_neg hq.le]
  let U:=X^2*Z^2*(q^5)⁻¹
  have hU:0≤U:=by unfold U; positivity
  have hT1:C^2*(q^5)⁻¹≤U:=by
    calc
      _≤(Z*X)^2*(q^5)⁻¹:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC hCx 2) (by positivity)
      _=U:=by unfold U; ring
  have hT2:A*C*B*(q^7)⁻¹≤U:=by
    calc
      _≤(q*X)*(Z*X)*(q*Z)*(q^7)⁻¹:=by gcongr
      _=U:=by unfold U; field_simp [hq.ne'] <;> ring
  have hT3:A^2*Z^2*(q^7)⁻¹≤U:=by
    calc
      _≤(q*X)^2*Z^2*(q^7)⁻¹:=by gcongr
      _=U:=by unfold U; field_simp [hq.ne'] <;> ring
  have hT4:A^2*B^2*(q^9)⁻¹≤U:=by
    calc
      _≤(q*X)^2*(q*Z)^2*(q^9)⁻¹:=by gcongr
      _=U:=by unfold U; field_simp [hq.ne'] <;> ring
  have hT6:X^2*B^2*(q^7)⁻¹≤U:=by
    calc
      _≤X^2*(q*Z)^2*(q^7)⁻¹:=by gcongr
      _=U:=by unfold U; field_simp [hq.ne'] <;> ring
  unfold londonCoulombDirectional4
  rw [h5,h7,h9]
  let u1:=6*⟪z,x⟫_ℝ^2*(q^5)⁻¹
  let u2:=60*⟪v,x⟫_ℝ*⟪z,x⟫_ℝ*⟪v,z⟫_ℝ*(q^7)⁻¹
  let u3:=15*⟪v,x⟫_ℝ^2*Z^2*(q^7)⁻¹
  let u4:=105*⟪v,x⟫_ℝ^2*⟪v,z⟫_ℝ^2*(q^9)⁻¹
  let u5:=3*X^2*Z^2*(q^5)⁻¹
  let u6:=15*X^2*⟪v,z⟫_ℝ^2*(q^7)⁻¹
  change |u1-u2-u3+u4+u5-u6|≤204*X^2*Z^2*(q^5)⁻¹
  have H1:|u1|≤6*U:=by
    unfold u1; rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(6:ℝ)),abs_pow,abs_of_nonneg (by positivity:0≤(q^5)⁻¹)]
    have H:=mul_le_mul_of_nonneg_left hT1 (by norm_num:(0:ℝ)≤6)
    change _≤_ at H
    unfold C at H
    nlinarith only [H]
  have H2:|u2|≤60*U:=by
    unfold u2; simp only [abs_mul,abs_of_nonneg (by norm_num:0≤(60:ℝ)),abs_of_nonneg (by positivity:0≤(q^7)⁻¹)]
    have H:=mul_le_mul_of_nonneg_left hT2 (by norm_num:(0:ℝ)≤60)
    unfold A B C at H; nlinarith only [H]
  have H3:|u3|≤15*U:=by
    unfold u3; simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num:0≤(15:ℝ)),abs_of_nonneg hZ,abs_of_nonneg (by positivity:0≤(q^7)⁻¹)]
    have H:=mul_le_mul_of_nonneg_left hT3 (by norm_num:(0:ℝ)≤15)
    unfold A at H; nlinarith only [H]
  have H4:|u4|≤105*U:=by
    unfold u4; simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num:0≤(105:ℝ)),abs_of_nonneg (by positivity:0≤(q^9)⁻¹)]
    have H:=mul_le_mul_of_nonneg_left hT4 (by norm_num:(0:ℝ)≤105)
    unfold A B at H; nlinarith only [H]
  have H5:|u5|≤3*U:=by unfold u5 U; rw [abs_of_nonneg (by positivity)]; ring_nf; rfl
  have H6:|u6|≤15*U:=by
    unfold u6; simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num:0≤(15:ℝ)),abs_of_nonneg hX,abs_of_nonneg (by positivity:0≤(q^7)⁻¹)]
    have H:=mul_le_mul_of_nonneg_left hT6 (by norm_num:(0:ℝ)≤15)
    unfold B at H; nlinarith only [H]
  have H₁:=abs_sub u1 u2
  have H₂:=abs_sub (u1-u2) u3
  have H₃:=abs_add_le (u1-u2-u3) u4
  have H₄:=abs_add_le (u1-u2-u3+u4) u5
  have H₅:=abs_sub (u1-u2-u3+u4+u5) u6
  have hFin:|u1-u2-u3+u4+u5-u6|≤204*U:=by linarith only [H1,H2,H3,H4,H5,H6,H₁,H₂,H₃,H₄,H₅]
  unfold U at hFin
  nlinarith only [hFin]

#print axioms actual_london_coulomb_directional4_deriv
#print axioms actual_london_coulomb_directional4_bound
end
end LondonLower
