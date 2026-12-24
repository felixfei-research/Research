import BaurPhysicalExplicitIBP

open MeasureTheory Set Real Filter intervalIntegral
noncomputable section
namespace BaurAnnulus

def tailD (x : ℝ) := a/x^2

theorem physical_tail_derivative (x : ℝ) (hx : 0<x) :
    HasDerivAt etaTail (tailD x) x := by
  have hi := (hasDerivAt_id x).inv hx.ne'
  unfold etaTail tailD
  convert (hi.const_mul a).const_sub 1 using 1
  simp [div_eq_mul_inv]

theorem physical_h_endpoint : h b=0 := by
  have hb : b≠0 := by linarith [b_bounds.1]
  simp [h,hb]

theorem physical_tail_endpoint : etaTail a=0 := by simp [etaTail,a_pos.ne']

theorem physical_qn_tail_identity (m : ℕ) :
    (∫ x in Icc a b, qDensity m etaTail tailD x) -
    (∫ x in Icc a b, nDensity m etaTail x) =
      -coeff m*mass m etaTail+holeCostTail m := by
  have hab : a≤b := by unfold b; linarith
  have he : ContinuousOn etaTail (uIcc a b) := by
    rw [uIcc_of_le hab]; exact etaTail_continuousOn a_pos
  have hd : ContinuousOn tailD (uIcc a b) := by
    rw [uIcc_of_le hab]
    unfold tailD
    exact continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx => (sq_pos_of_pos (a_pos.trans_le hx.1)).ne')
  have hq : IntervalIntegrable (qDensity m etaTail tailD) volume a b := by
    apply ContinuousOn.intervalIntegrable
    unfold qDensity
    exact (p_continuous m).continuousOn.mul (((continuousOn_const.mul he).add (h_continuous.continuousOn.mul hd)).pow 2)
  have hn : IntervalIntegrable (nDensity m etaTail) volume a b := by
    apply ContinuousOn.intervalIntegrable
    unfold nDensity
    exact (w_continuous m).continuousOn.mul ((h_continuous.continuousOn.mul he).pow 2)
  have hm : IntervalIntegrable (fun x=> w m x*h x*(etaTail x)^2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact ((w_continuous m).continuousOn.mul h_continuous.continuousOn).mul (he.pow 2)
  have hc : IntervalIntegrable (costDensity m tailD) volume a b := by
    apply ContinuousOn.intervalIntegrable
    unfold costDensity
    exact ((p_continuous m).continuousOn.mul (h_continuous.continuousOn.pow 2)).mul (hd.pow 2)
  have hID := physical_explicit_interval_ibp m etaTail tailD a b
    (fun x hx => by
      rw [uIcc_of_le hab] at hx
      exact physical_tail_derivative x (a_pos.trans_le hx.1)) hq hn hm hc
  simp [boundaryPrimitive,physical_h_endpoint,physical_tail_endpoint] at hID
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab] at hID
  simpa [mass,holeCostTail,costDensity,tailD,integral_Icc_eq_integral_Ioc] using hID

theorem physical_tail_trial_1_2_negative :
    (∫ x in Icc a b, qDensity 1 etaTail tailD x) -
        (∫ x in Icc a b, nDensity 1 etaTail x)<0 ∧
    (∫ x in Icc a b, qDensity 2 etaTail tailD x) -
        (∫ x in Icc a b, nDensity 2 etaTail x)<0 := by
  rw [physical_qn_tail_identity,physical_qn_tail_identity]
  have ht := all_explicit_trial_numerators_negative
  constructor
  · have h1 : coeff 1=(b-2)/b := by unfold coeff; norm_num; ring
    rw [h1]
    convert ht.2.1 using 1 <;> ring
  · have h2 : coeff 2=(b-3)/b := by unfold coeff; norm_num; ring
    rw [h2]
    convert ht.2.2 using 1 <;> ring

#print axioms BaurAnnulus.physical_tail_derivative
#print axioms BaurAnnulus.physical_qn_tail_identity
#print axioms BaurAnnulus.physical_tail_trial_1_2_negative
end BaurAnnulus
