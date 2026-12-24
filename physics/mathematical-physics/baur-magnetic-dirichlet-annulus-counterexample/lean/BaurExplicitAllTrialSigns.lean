import BaurExplicitCost
open MeasureTheory Set Real Filter
noncomputable section
namespace BaurAnnulus

theorem w_continuous (m : ℕ) : Continuous (w m) := by
  unfold w
  exact (continuous_id.pow m).mul (Real.continuous_exp.comp continuous_id.neg)

theorem h_continuous : Continuous h := by
  unfold h
  exact continuous_const.sub (continuous_id.div_const b)

theorem eta0_continuousOn {c d : ℝ} (hc : 0<c) :
    ContinuousOn eta0 (Icc c d) := by
  have hs : ContinuousOn (fun x : ℝ => x/a) (Icc c d) :=
    continuous_id.continuousOn.div_const a
  have hlog : ContinuousOn (fun x : ℝ => Real.log (x/a)) (Icc c d) :=
    hs.log (fun x hx => (div_pos (hc.trans_le hx.1) a_pos).ne')
  let f := fun x : ℝ => Real.log (x/a)/L
  have hf : ContinuousOn f (Icc c d) := hlog.div_const L
  have he : eta0 = fun x => (1+f x-|1-f x|)/2 := by
    funext x
    change min 1 (f x) = _
    by_cases hx : f x≤1
    · rw [min_eq_right hx,abs_of_nonneg (sub_nonneg.mpr hx)]
      ring
    · have hx' := le_of_not_ge hx
      rw [min_eq_left hx',abs_of_nonpos (sub_nonpos.mpr hx')]
      ring
  rw [he]
  exact ((continuousOn_const.add hf).sub (continuousOn_const.sub hf).abs).div_const 2

theorem etaTail_continuousOn {c d : ℝ} (hc : 0<c) :
    ContinuousOn etaTail (Icc c d) := by
  unfold etaTail
  have hi : ContinuousOn (fun x : ℝ => a/x) (Icc c d) :=
    continuousOn_const.div continuousOn_id (fun x hx => (hc.trans_le hx.1).ne')
  exact continuousOn_const.sub hi

theorem actual_mass_integrable (m : ℕ) (η : ℝ→ℝ)
    (hη : ContinuousOn η (Icc a b)) :
    IntegrableOn (fun x => w m x*h x*(η x)^2) (Icc a b) :=
  (((w_continuous m).continuousOn.mul h_continuous.continuousOn).mul (hη.pow 2)).integrableOn_Icc

theorem p_continuous (m : ℕ) : Continuous (p m) := by
  unfold p
  exact (continuous_id.pow (m+1)).mul (Real.continuous_exp.comp continuous_id.neg)

theorem holeCost0_integrable :
    IntegrableOn (fun x => p 0 x*(h x)^2*(1/(x*L))^2) (Icc a 1) := by
  have hd : ContinuousOn (fun x : ℝ => 1/(x*L)) (Icc a 1) :=
    continuousOn_const.div (continuousOn_id.mul continuousOn_const)
      (fun x hx => (mul_pos (a_pos.trans_le hx.1) L_pos).ne')
  exact (((p_continuous 0).continuousOn.mul (h_continuous.continuousOn.pow 2)).mul
    (hd.pow 2)).integrableOn_Icc

theorem holeCostTail_integrable (m : ℕ) :
    IntegrableOn (fun x => p m x*(h x)^2*(a/x^2)^2) (Icc a b) := by
  have hd : ContinuousOn (fun x : ℝ => a/x^2) (Icc a b) :=
    continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx => (sq_pos_of_pos (a_pos.trans_le hx.1)).ne')
  exact (((p_continuous m).continuousOn.mul (h_continuous.continuousOn.pow 2)).mul
    (hd.pow 2)).integrableOn_Icc

/-- The actual three explicit trial numerators are strictly negative.
The six compact-interval integrability hypotheses of the preceding
theorem have been discharged for these exact functions. -/
theorem all_explicit_trial_numerators_negative :
    -(b-1)/b*mass 0 eta0+holeCost0<0 ∧
    -(b-2)/b*mass 1 etaTail+holeCostTail 1<0 ∧
    -(b-3)/b*mass 2 etaTail+holeCostTail 2<0 :=
  actual_three_trial_negative
    (actual_mass_integrable 0 eta0 (eta0_continuousOn a_pos))
    (actual_mass_integrable 1 etaTail (etaTail_continuousOn a_pos))
    (actual_mass_integrable 2 etaTail (etaTail_continuousOn a_pos))
    holeCost0_integrable (holeCostTail_integrable 1) (holeCostTail_integrable 2)

#print axioms actual_mass_integrable
#print axioms holeCost0_integrable
#print axioms holeCostTail_integrable
#print axioms all_explicit_trial_numerators_negative
end BaurAnnulus
