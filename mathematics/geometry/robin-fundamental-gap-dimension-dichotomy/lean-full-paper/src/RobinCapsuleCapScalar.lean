import RobinCapsuleScalarCS
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal Interval
namespace RobinFull
set_option maxHeartbeats 1800000
theorem cap_scalar_diff_bound {a b x:ℝ} (hab:a<b) (hx:x∈Icc a b) {g:ℝ→ℝ} (hg:ContDiff ℝ 1 g):
    (g x-g a)^2≤(b-a)*(∫ y in Ioo a b,(deriv g y)^2) := by
  by_cases h:x=a
  · rw [h,sub_self,zero_pow (by decide:2≠0)];exact mul_nonneg (sub_nonneg.mpr hab.le) (integral_nonneg (fun _=>sq_nonneg _))
  have H:=cap_axial_point_sq (lt_of_le_of_ne hx.1 (Ne.symm h)) hg
  have hI:IntegrableOn (fun y=>(deriv g y)^2) (Ioo a b):=((hg.continuous_deriv (by simp)).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  exact H.trans (mul_le_mul (sub_le_sub_right hx.2 _) (integral_mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hx.2) le_rfl) (ae_of_all _ fun _=>sq_nonneg _) hI)
    (integral_nonneg (fun _=>sq_nonneg _)) (sub_nonneg.mpr hab.le))
theorem cap_scalar_right_diff_bound {a b x:ℝ} (hab:a<b) (hx:x∈Icc a b) {g:ℝ→ℝ} (hg:ContDiff ℝ 1 g):
    (g x-g b)^2≤(b-a)*(∫ y in Ioo a b,(deriv g y)^2) := by
  by_cases h:x=b
  · rw [h,sub_self,zero_pow (by decide:2≠0)];exact mul_nonneg (sub_nonneg.mpr hab.le) (integral_nonneg (fun _=>sq_nonneg _))
  have H:=cap_axial_point_sq (lt_of_le_of_ne hx.2 h) hg
  have hI:IntegrableOn (fun y=>(deriv g y)^2) (Ioo a b):=((hg.continuous_deriv (by simp)).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [show (g x-g b)^2=(g b-g x)^2 by ring] 
  exact H.trans (mul_le_mul (sub_le_sub_left hx.1 _) (integral_mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left hx.1) le_rfl) (ae_of_all _ fun _=>sq_nonneg _) hI)
    (integral_nonneg (fun _=>sq_nonneg _)) (sub_nonneg.mpr hab.le))
theorem cap_scalar_slice_mass {a b:ℝ} (hab:a<b) {g:ℝ→ℝ} (hg:ContDiff ℝ 1 g):
    (∫ x in Ioo a b,g x^2)≤2*(b-a)*g a^2+2*(b-a)^2*(∫ x in Ioo a b,(deriv g x)^2) := by
  let C:=2*g a^2+2*(b-a)*(∫ x in Ioo a b,(deriv g x)^2)
  have H:(∫ x in Ioo a b,g x^2)≤∫ _ :ℝ in Ioo a b,C:=by
    apply integral_mono_ae ((hg.continuous.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self) (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have H:=cap_scalar_diff_bound hab (Ioo_subset_Icc_self hx) hg
    dsimp [C]
    linarith [sq_nonneg (g x-2*g a)]
  rw [integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),smul_eq_mul] at H
  exact H.trans_eq (by unfold C;ring)
theorem cap_scalar_left_slice_mass {a b:ℝ} (hab:a<b) {g:ℝ→ℝ} (hg:ContDiff ℝ 1 g):
    (∫ x in Ioo a b,g x^2)≤2*(b-a)*g b^2+2*(b-a)^2*(∫ x in Ioo a b,(deriv g x)^2) := by
  let C:=2*g b^2+2*(b-a)*(∫ x in Ioo a b,(deriv g x)^2)
  have H:(∫ x in Ioo a b,g x^2)≤∫ _ :ℝ in Ioo a b,C:=by
    apply integral_mono_ae ((hg.continuous.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self) (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have H:=cap_scalar_right_diff_bound hab (Ioo_subset_Icc_self hx) hg
    dsimp [C]
    linarith [sq_nonneg (g x-2*g b)]
  rw [integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),smul_eq_mul] at H
  exact H.trans_eq (by unfold C;ring)
#print axioms cap_scalar_diff_bound
#print axioms cap_scalar_right_diff_bound
#print axioms cap_scalar_slice_mass
#print axioms cap_scalar_left_slice_mass
end RobinFull
