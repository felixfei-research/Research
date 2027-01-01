import RobinBoundedTrialBumps
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
set_option maxHeartbeats 1100000
def boundedTrialCombo (a b x : ℝ) := a*boundedTrialBump 0 x+b*boundedTrialBump 1 x
def boundedTrialMassMin : ℝ := min (∫ x in Ioo (0:ℝ) 1,(boundedTrialBump 0 x)^2)
  (∫ x in Ioo (0:ℝ) 1,(boundedTrialBump 1 x)^2)
def boundedTrialDerivMax : ℝ := 2*max (∫ x in Ioo (0:ℝ) 1,(deriv (boundedTrialBump 0) x)^2)
  (∫ x in Ioo (0:ℝ) 1,(deriv (boundedTrialBump 1) x)^2)
theorem bounded_trial_mass_min_pos : 0<boundedTrialMassMin := lt_min (bounded_trial_bump_mass_pos 0) (bounded_trial_bump_mass_pos 1)
theorem bounded_trial_deriv_max_nonneg : 0≤boundedTrialDerivMax := by
  unfold boundedTrialDerivMax
  exact mul_nonneg (by norm_num) ((integral_nonneg (fun _=>sq_nonneg _)).trans (le_max_left _ _))
theorem bounded_trial_combo_smooth (a b : ℝ) : ContDiff ℝ 1 (boundedTrialCombo a b) :=
  (((bounded_trial_bump_smooth 0).of_le (by norm_num)).const_smul a).add (((bounded_trial_bump_smooth 1).of_le (by norm_num)).const_smul b)
theorem bounded_trial_combo_support (a b : ℝ) : ∀ x∉Icc (1/4:ℝ) (3/4),boundedTrialCombo a b x=0 := by
  intro x hx
  have h0 : boundedTrialBump 0 x=0:=by by_contra h; exact hx (bounded_trial_bump_support 0 h)
  have h1 : boundedTrialBump 1 x=0:=by by_contra h; exact hx (bounded_trial_bump_support 1 h)
  simp [boundedTrialCombo,h0,h1]
theorem bounded_trial_combo_mass_lower (a b : ℝ) :
    boundedTrialMassMin*(a^2+b^2)≤∫ x in Ioo (0:ℝ) 1,(boundedTrialCombo a b x)^2 := by
  unfold boundedTrialCombo
  rw [bounded_trial_combo_mass,mul_add]
  exact add_le_add (by rw [mul_comm];exact mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _))
    (by rw [mul_comm];exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _))
theorem bounded_trial_combo_deriv_upper (a b : ℝ) :
    (∫ x in Ioo (0:ℝ) 1,(deriv (boundedTrialCombo a b) x)^2)≤boundedTrialDerivMax*(a^2+b^2) := by
  have he (x : ℝ) : deriv (boundedTrialCombo a b) x=a*deriv (boundedTrialBump 0) x+b*deriv (boundedTrialBump 1) x := by
    exact (((((bounded_trial_bump_smooth 0).differentiable (by norm_num) x).hasDerivAt).const_mul a).add
      ((((bounded_trial_bump_smooth 1).differentiable (by norm_num) x).hasDerivAt).const_mul b)).deriv
  have h0 : Integrable (fun x=>(deriv (boundedTrialBump 0) x)^2) (volume.restrict (Ioo (0:ℝ) 1)):=
    (((bounded_trial_bump_smooth 0).continuous_deriv (by norm_num)).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h1 : Integrable (fun x=>(deriv (boundedTrialBump 1) x)^2) (volume.restrict (Ioo (0:ℝ) 1)):=
    (((bounded_trial_bump_smooth 1).continuous_deriv (by norm_num)).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hG : Integrable (fun x=>(deriv (boundedTrialCombo a b) x)^2) (volume.restrict (Ioo (0:ℝ) 1)):=
    (((bounded_trial_combo_smooth a b).continuous_deriv (by norm_num)).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have H:=integral_mono hG ((h0.const_mul (2*a^2)).add (h1.const_mul (2*b^2))) (fun x=>by
    change (deriv (boundedTrialCombo a b) x)^2≤2*a^2*(deriv (boundedTrialBump 0) x)^2+2*b^2*(deriv (boundedTrialBump 1) x)^2
    rw [he]
    nlinarith [sq_nonneg (a*deriv (boundedTrialBump 0) x-b*deriv (boundedTrialBump 1) x)])
  change _≤(∫ x in Ioo (0:ℝ) 1,2*a^2*(deriv (boundedTrialBump 0) x)^2+2*b^2*(deriv (boundedTrialBump 1) x)^2) at H
  have hA : Integrable (fun x=>2*a^2*(deriv (boundedTrialBump 0) x)^2) (volume.restrict (Ioo (0:ℝ) 1)):=h0.const_mul _
  have hB : Integrable (fun x=>2*b^2*(deriv (boundedTrialBump 1) x)^2) (volume.restrict (Ioo (0:ℝ) 1)):=h1.const_mul _
  rw [integral_add hA hB,integral_const_mul,integral_const_mul] at H
  apply H.trans
  unfold boundedTrialDerivMax
  rw [mul_add]
  have hA':=mul_le_mul_of_nonneg_left (le_max_left (∫ x in Ioo (0:ℝ) 1,(deriv (boundedTrialBump 0) x)^2)
    (∫ x in Ioo (0:ℝ) 1,(deriv (boundedTrialBump 1) x)^2)) (show 0≤2*a^2 by positivity)
  have hB':=mul_le_mul_of_nonneg_left (le_max_right (∫ x in Ioo (0:ℝ) 1,(deriv (boundedTrialBump 0) x)^2)
    (∫ x in Ioo (0:ℝ) 1,(deriv (boundedTrialBump 1) x)^2)) (show 0≤2*b^2 by positivity)
  nlinarith only [hA',hB']
#print axioms bounded_trial_mass_min_pos
#print axioms bounded_trial_deriv_max_nonneg
#print axioms bounded_trial_combo_smooth
#print axioms bounded_trial_combo_support
#print axioms bounded_trial_combo_mass_lower
#print axioms bounded_trial_combo_deriv_upper
end RobinFull
