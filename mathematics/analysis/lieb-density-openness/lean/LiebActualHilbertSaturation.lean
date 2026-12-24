import LiebActualSmoothBoundedMapGraph

/-! Actual smooth bounded wavefunction truncation Tε(u)=u/√(1+ε‖u‖²).
Its genuine Fréchet derivative has global norm at most two; the
value is bounded by ε⁻¹ᐟ² and |Tε(u)|≤|u|. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def actualSaturationCoeff (ε : ℝ) (u:H) := (Real.sqrt (1+ε*‖u‖^2))⁻¹
def actualSaturation (ε : ℝ) (u:H) := actualSaturationCoeff ε u • u
def actualSaturationJet (ε : ℝ) (u:H) : H→L[ℝ]H :=
  actualSaturationCoeff ε u • ContinuousLinearMap.id ℝ H -
    (ε*(actualSaturationCoeff ε u)^3) • (innerSL ℝ u).smulRight u

theorem actual_saturation_coeff_bounds (ε : ℝ) (hε : 0<ε) (u:H) :
    0<actualSaturationCoeff ε u ∧ actualSaturationCoeff ε u≤1 ∧
    ε*(actualSaturationCoeff ε u)^2*‖u‖^2≤1 := by
  let q := Real.sqrt (1+ε*‖u‖^2)
  have hRad : 0≤1+ε*‖u‖^2 := by positivity
  have hq2 : q^2=1+ε*‖u‖^2 := Real.sq_sqrt hRad
  have hq : 0<q := Real.sqrt_pos.mpr (by positivity)
  have hq1 : 1≤q := (Real.le_sqrt (by norm_num) hRad).mpr (by nlinarith only [mul_nonneg hε.le (sq_nonneg ‖u‖)])
  refine ⟨inv_pos.mpr hq,(inv_le_one₀ hq).mpr hq1,?_⟩
  change ε*(q⁻¹)^2*‖u‖^2≤1
  rw [inv_pow]
  have h : 0<q^2 := sq_pos_of_pos hq
  rw [show ε*(q^2)⁻¹*‖u‖^2=ε*‖u‖^2/(q^2) by ring]
  exact (div_le_one h).mpr (by linarith only [hq2])

theorem actual_saturation_bounds (ε : ℝ) (hε : 0<ε) (u:H) :
    ‖actualSaturation ε u‖≤‖u‖ ∧ ‖actualSaturation ε u‖≤(Real.sqrt ε)⁻¹ := by
  have h := actual_saturation_coeff_bounds ε hε u
  rw [actualSaturation,norm_smul,Real.norm_of_nonneg h.1.le]
  refine ⟨mul_le_of_le_one_left (norm_nonneg _) h.2.1,?_⟩
  apply (sq_le_sq₀ (mul_nonneg h.1.le (norm_nonneg _)) (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp
  rw [mul_pow,inv_pow,Real.sq_sqrt hε.le]
  rw [←one_div]
  apply (le_div_iff₀ hε).mpr
  simpa only [one_div,mul_comm,mul_left_comm,mul_assoc] using h.2.2

theorem actual_saturation_derivative (ε : ℝ) (hε : 0<ε) (u:H) :
    HasFDerivAt (actualSaturation ε) (actualSaturationJet ε u) u := by
  have hR : 0<1+ε*‖u‖^2 := by positivity
  have hDa := (((hasFDerivAt_id u).norm_sq.const_mul ε).const_add 1).sqrt hR.ne'
  have hI := (hasDerivAt_inv (Real.sqrt_pos.mpr hR).ne').comp_hasFDerivAt u hDa
  have h := hI.smul (hasFDerivAt_id u)
  convert h using 1
  ext w
  simp only [actualSaturationJet,actualSaturationCoeff,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,smul_smul]
  have hq : Real.sqrt (1+ε*‖u‖^2)≠0 := (Real.sqrt_pos.mpr hR).ne'
  rw [sub_eq_add_neg,←neg_smul]
  congr 1
  · congr 1
    simp only [id_eq,smul_eq_mul]
    field_simp [hq] <;> ring

theorem actual_saturation_jet_continuous (ε : ℝ) (hε : 0<ε) :
    Continuous (actualSaturationJet ε : H→H→L[ℝ]H) := by
  have hA : Continuous (actualSaturationCoeff ε : H→ℝ) := by
    unfold actualSaturationCoeff
    exact (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul (continuous_norm.pow 2)))).inv₀
      (fun x=>(Real.sqrt_pos.mpr (by positivity : 0<1+ε*‖x‖^2)).ne')
  unfold actualSaturationJet
  exact (hA.smul continuous_const).sub ((continuous_const.mul (hA.pow 3)).smul
    (((ContinuousLinearMap.smulRightL ℝ H H).continuous.comp (innerSL ℝ).continuous).clm_apply continuous_id))

theorem actual_saturation_jet_bound (ε : ℝ) (hε : 0<ε) (u:H) :
    ‖actualSaturationJet ε u‖≤2 := by
  have h := actual_saturation_coeff_bounds ε hε u
  have hB : ‖(innerSL ℝ u).smulRight u‖≤‖u‖^2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
    intro w
    rw [ContinuousLinearMap.smulRight_apply,innerSL_apply,norm_smul]
    calc
      _ ≤ (‖u‖*‖w‖)*‖u‖ := mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
      _ = _ := by ring
  have hNon : 0≤ε*actualSaturationCoeff ε u^3 := mul_nonneg hε.le (pow_nonneg h.1.le _)
  unfold actualSaturationJet
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg h.1.le,Real.norm_of_nonneg hNon]
  have hI : ‖ContinuousLinearMap.id ℝ H‖≤1 := ContinuousLinearMap.norm_id_le
  have hFirst := (mul_le_mul_of_nonneg_left hI h.1.le).trans (by simpa only [mul_one] using h.2.1)
  have hSecond : ε*actualSaturationCoeff ε u^3*‖(innerSL ℝ u).smulRight u‖≤1 := calc
    _ ≤ ε*actualSaturationCoeff ε u^3*‖u‖^2 := mul_le_mul_of_nonneg_left hB hNon
    _ = actualSaturationCoeff ε u*(ε*actualSaturationCoeff ε u^2*‖u‖^2) := by ring
    _ ≤ 1 := (mul_le_mul_of_nonneg_left h.2.2 h.1.le).trans (by simpa only [mul_one] using h.2.1)
  linarith only [hFirst,hSecond]

#print axioms actual_saturation_coeff_bounds
#print axioms actual_saturation_bounds
#print axioms actual_saturation_derivative
#print axioms actual_saturation_jet_continuous
#print axioms actual_saturation_jet_bound
end LiebFiniteSpinSewing
