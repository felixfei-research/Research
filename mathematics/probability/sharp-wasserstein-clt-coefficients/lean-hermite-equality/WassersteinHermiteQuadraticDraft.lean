import WassersteinHermiteSufficiencyCoreDraft

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def CubicTensor.potential (K : CubicTensor E) (tr : E) (x : E) : ℝ :=
  (18:ℝ)⁻¹ * K.cubic x - (6:ℝ)⁻¹ * inner ℝ tr x

theorem CubicTensor.potential_diff (K : CubicTensor E) (tr : E) {m : WithTop ℕ∞} :
    ContDiff ℝ m (K.potential tr) := by
  have h : ContDiff ℝ m (fun x=>K.leftMap x x) :=
    K.leftMap.contDiff.clm_apply contDiff_id
  have hh : ContDiff ℝ m (fun x=>inner ℝ (K.bilin x x) x) := h.inner ℝ contDiff_id
  simp only [K.inner_bilin] at hh
  exact (hh.const_smul ((18:ℝ)⁻¹)).sub (((innerSL ℝ tr).contDiff).const_smul ((6:ℝ)⁻¹))

theorem CubicTensor.potential_deriv (K : CubicTensor E) (tr x : E) :
    fderiv ℝ (K.potential tr) x = innerSL ℝ (K.hermiteField tr x) := by
  have hd := K.hermiteField_deriv 0 x
  have hb0 := K.leftMap.hasFDerivAt (x:=x) |>.clm_apply (hasFDerivAt_id x)
  have hb : HasFDerivAt (fun y=>K.bilin y y) ((2:ℝ) • K.leftMap x) x := by
    convert hb0 using 1
    ext w
    simp [ContinuousLinearMap.flip_apply,K.bilin_comm w x,two_smul]
  have hc := (hb.inner ℝ (hasFDerivAt_id x)).const_smul ((18:ℝ)⁻¹)
  have ht := ((innerSL ℝ tr).hasFDerivAt (x:=x)).const_smul ((6:ℝ)⁻¹)
  have hf := hc.sub ht
  have he : (fun y=>(18:ℝ)⁻¹ * inner ℝ (K.bilin y y) y - (6:ℝ)⁻¹*(innerSL ℝ tr) y)=K.potential tr := by
    funext y
    simp [K.inner_bilin,CubicTensor.potential,CubicTensor.cubic]
  change HasFDerivAt (fun y=>(18:ℝ)⁻¹*inner ℝ (K.bilin y y) y-(6:ℝ)⁻¹*(innerSL ℝ tr) y) _ x at hf
  rw [he] at hf
  rw [hf.fderiv]
  ext w
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply,
    id_eq,ContinuousLinearMap.id_apply,innerSL_apply,CubicTensor.hermiteField,
    real_inner_smul_left,real_inner_smul_right,inner_sub_left,K.leftMap_apply,smul_eq_mul]
  rw [K.inner_bilin x w x,K.symm23 x w x,K.inner_bilin x x w]
  ring

theorem CubicTensor.bilin_norm_le (K : CubicTensor E) (x y : E) :
    ‖K.bilin x y‖ ≤ ‖K.leftMap‖*‖x‖*‖y‖ :=
  ((K.leftMap x).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (K.leftMap.le_opNorm x) (norm_nonneg _))

theorem CubicTensor.hermite_norm_le (K : CubicTensor E) (tr x : E) :
    ‖K.hermiteField tr x‖ ≤ (‖K.leftMap‖+‖tr‖+1)*(1+‖x‖)^2 := by
  unfold CubicTensor.hermiteField
  rw [norm_smul,show ‖(1/6:ℝ)‖=1/6 by norm_num]
  have h := (norm_sub_le (K.bilin x x) tr).trans
    (add_le_add_right (K.bilin_norm_le x x) _)
  calc
    _ ≤ 1/6*(‖K.leftMap‖*‖x‖*‖x‖+‖tr‖) := by gcongr
    _ ≤ _ := by
      nlinarith only [norm_nonneg (K.leftMap),norm_nonneg tr,norm_nonneg x,
        mul_nonneg (norm_nonneg (K.leftMap)) (sq_nonneg ‖x‖),
        mul_nonneg (norm_nonneg tr) (sq_nonneg ‖x‖),
        mul_nonneg (norm_nonneg (K.leftMap)) (norm_nonneg x),
        mul_nonneg (norm_nonneg tr) (norm_nonneg x),sq_nonneg ‖x‖]

theorem CubicTensor.potential_norm_le (K : CubicTensor E) (tr x : E) :
    ‖K.potential tr x‖ ≤ (‖K.leftMap‖+‖tr‖+1)*(1+‖x‖)^3 := by
  have hC := (norm_inner_le_norm (𝕜:=ℝ) (K.bilin x x) x).trans
    (mul_le_mul_of_nonneg_right (K.bilin_norm_le x x) (norm_nonneg _))
  rw [K.inner_bilin] at hC
  have hT := norm_inner_le_norm (𝕜:=ℝ) tr x
  unfold CubicTensor.potential CubicTensor.cubic
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ ‖K.leftMap‖*‖x‖*‖x‖*‖x‖/18 + ‖tr‖*‖x‖/6 := by
      rw [mul_comm ((18:ℝ)⁻¹),mul_comm ((6:ℝ)⁻¹),←div_eq_mul_inv,←div_eq_mul_inv,norm_div,norm_div,show ‖(18:ℝ)‖=18 by norm_num,show ‖(6:ℝ)‖=6 by norm_num]
      exact add_le_add (div_le_div_of_nonneg_right hC (by norm_num)) (div_le_div_of_nonneg_right hT (by norm_num))
    _ ≤ _ := by
      have hx : ‖x‖≤1+‖x‖ := by linarith
      have h1 : (1:ℝ)≤1+‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
      have hcube : ‖x‖*‖x‖*‖x‖≤(1+‖x‖)^3 := by
        rw [pow_succ,pow_two]
        gcongr
      have hlin : ‖x‖≤(1+‖x‖)^3 := hx.trans (by nlinarith only [norm_nonneg x,sq_nonneg ‖x‖,mul_nonneg (norm_nonneg x) (sq_nonneg ‖x‖)])
      calc
        _ ≤ ‖K.leftMap‖*((1+‖x‖)^3)+‖tr‖*((1+‖x‖)^3) := by
          apply add_le_add
          · calc
              _ ≤ ‖K.leftMap‖*(‖x‖*‖x‖*‖x‖) := by
                rw [←mul_assoc,←mul_assoc]
                exact div_le_self (by positivity) (by norm_num)
              _ ≤ _ := by gcongr
          · exact (div_le_self (by positivity) (by norm_num)).trans (by gcongr)
        _ ≤ _ := by rw [←add_mul]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem integrable_weighted_of_power_bound {G : Type*} [NormedAddCommGroup G] (μ : Measure E) {W : E → E}
    (hW : AEStronglyMeasurable W μ) {F : E → G} (hF : Continuous F) {A a : ℝ}
    (hA : 0≤A) (hbound : ∀ x, ‖F x‖≤A*(1+‖x‖)^a)
    (hInt : Integrable (fun x=>(1+‖x‖)^a*‖W x‖) μ) :
    Integrable (fun x=>‖F x‖*‖W x‖) μ := by
  refine (hInt.const_mul A).mono' (hF.norm.aestronglyMeasurable.mul hW.norm) ?_
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)

#print axioms CubicTensor.potential_deriv
end WassersteinHermite
