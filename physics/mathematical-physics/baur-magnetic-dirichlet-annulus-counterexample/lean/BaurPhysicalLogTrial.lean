import BaurPhysicalTailTrial

open MeasureTheory Set Real Filter intervalIntegral
noncomputable section
namespace BaurAnnulus

def logEta (x : ℝ) := Real.log (x/a)/L
def logD (x : ℝ) := 1/(x*L)

theorem physical_log_cutoff_derivative (x : ℝ) (hx : 0<x) :
    HasDerivAt logEta (logD x) x := by
  have h0 := ((hasDerivAt_id x).div_const a).log (div_pos hx a_pos).ne'
  unfold logEta logD
  convert h0.div_const L using 1
  simp
  field_simp [hx.ne',a_pos.ne',L_pos.ne']

theorem physical_log_eta_eq_left (x : ℝ) (hx : x∈Icc a 1) : eta0 x=logEta x := by
  unfold eta0 logEta
  apply min_eq_right
  apply (div_le_iff₀ L_pos).2
  rw [one_mul]
  unfold L
  exact Real.log_le_log (div_pos (a_pos.trans_le hx.1) a_pos)
    (div_le_div_of_nonneg_right hx.2 a_pos.le)

theorem physical_log_eta_eq_right (x : ℝ) (hx : x∈Icc 1 b) : eta0 x=1 := by
  unfold eta0
  apply min_eq_left
  apply (le_div_iff₀ L_pos).2
  rw [one_mul]
  unfold L
  exact Real.log_le_log (div_pos one_pos a_pos)
    (div_le_div_of_nonneg_right hx.1 a_pos.le)

theorem physical_log_endpoint_a : logEta a=0 := by simp [logEta,a_pos.ne']
theorem physical_log_endpoint_one : logEta 1=1 := by unfold logEta; change L/L=1; exact div_self L_pos.ne'

theorem physical_qn_and_mass_splits :
  (∫ x in a..1, nDensity 0 logEta x)+(∫ x in 1..b, nDensity 0 (fun _=>1) x)
    = ∫ x in a..b, nDensity 0 eta0 x ∧
  (∫ x in a..1, w 0 x*h x*(logEta x)^2)+(∫ x in 1..b, w 0 x*h x*((fun _ : ℝ=> (1:ℝ)) x)^2)
    = ∫ x in a..b, w 0 x*h x*(eta0 x)^2 := by
  have ha : a≤1 := a_lt_one.le
  have hb : 1≤b := by linarith [b_bounds.1]
  have hen : ContinuousOn eta0 (Icc a b) := eta0_continuousOn a_pos
  have h₁ : IntervalIntegrable (nDensity 0 eta0) volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha]
    exact ((w_continuous 0).continuousOn.mul ((h_continuous.continuousOn.mul (hen.mono (fun x hx => ⟨hx.1,hx.2.trans hb⟩))).pow 2))
  have h₂ : IntervalIntegrable (nDensity 0 eta0) volume 1 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    exact ((w_continuous 0).continuousOn.mul ((h_continuous.continuousOn.mul (hen.mono (fun x hx => ⟨ha.trans hx.1,hx.2⟩))).pow 2))
  have hm₁ : IntervalIntegrable (fun x => w 0 x*h x*(eta0 x)^2) volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha]
    exact ((w_continuous 0).continuousOn.mul h_continuous.continuousOn).mul ((hen.mono (fun x hx => ⟨hx.1,hx.2.trans hb⟩)).pow 2)
  have hm₂ : IntervalIntegrable (fun x => w 0 x*h x*(eta0 x)^2) volume 1 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    exact ((w_continuous 0).continuousOn.mul h_continuous.continuousOn).mul ((hen.mono (fun x hx => ⟨ha.trans hx.1,hx.2⟩)).pow 2)
  have e₁ : (∫ x in a..1, nDensity 0 logEta x) = ∫ x in a..1, nDensity 0 eta0 x := by
    apply intervalIntegral.integral_congr
    intro x hx; rw [uIcc_of_le ha] at hx
    simp [nDensity,physical_log_eta_eq_left x hx]
  have e₂ : (∫ x in 1..b, nDensity 0 (fun _=>1) x) = ∫ x in 1..b, nDensity 0 eta0 x := by
    apply intervalIntegral.integral_congr
    intro x hx; rw [uIcc_of_le hb] at hx
    simp [nDensity,physical_log_eta_eq_right x hx]
  have e₃ : (∫ x in a..1, w 0 x*h x*(logEta x)^2) = ∫ x in a..1, w 0 x*h x*(eta0 x)^2 := by
    apply intervalIntegral.integral_congr
    intro x hx; rw [uIcc_of_le ha] at hx
    simp [physical_log_eta_eq_left x hx]
  have e₄ : (∫ x in 1..b, w 0 x*h x*((fun _ : ℝ=> (1:ℝ)) x)^2) = ∫ x in 1..b, w 0 x*h x*(eta0 x)^2 := by
    apply intervalIntegral.integral_congr
    intro x hx; rw [uIcc_of_le hb] at hx
    simp [physical_log_eta_eq_right x hx]
  constructor
  · rw [e₁,e₂,intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  · rw [e₃,e₄,intervalIntegral.integral_add_adjacent_intervals hm₁ hm₂]

private theorem local_ibp_cont (eta deta : ℝ→ℝ) (l u : ℝ)
    (he : ∀ x∈uIcc l u, HasDerivAt eta (deta x) x)
    (hec : ContinuousOn eta (uIcc l u)) (hdc : ContinuousOn deta (uIcc l u)) :
    (∫ x in l..u, qDensity 0 eta deta x)-(∫ x in l..u, nDensity 0 eta x) =
      -coeff 0*(∫ x in l..u, w 0 x*h x*(eta x)^2) +
      (∫ x in l..u, costDensity 0 deta x) +
      boundaryPrimitive 0 eta u-boundaryPrimitive 0 eta l := by
  apply physical_explicit_interval_ibp 0 eta deta l u he
  · apply ContinuousOn.intervalIntegrable
    unfold qDensity
    exact (p_continuous 0).continuousOn.mul (((continuousOn_const.mul hec).add (h_continuous.continuousOn.mul hdc)).pow 2)
  · apply ContinuousOn.intervalIntegrable
    unfold nDensity
    exact (w_continuous 0).continuousOn.mul ((h_continuous.continuousOn.mul hec).pow 2)
  · apply ContinuousOn.intervalIntegrable
    exact ((w_continuous 0).continuousOn.mul h_continuous.continuousOn).mul (hec.pow 2)
  · apply ContinuousOn.intervalIntegrable
    unfold costDensity
    exact ((p_continuous 0).continuousOn.mul (h_continuous.continuousOn.pow 2)).mul (hdc.pow 2)

/-- The actual logarithmic trial numerator, split exactly at its physical
kink x=1. The boundary primitives coincide there and cancel. -/
theorem physical_qn_log_identity :
    ((∫ x in a..1, qDensity 0 logEta logD x) +
      (∫ x in 1..b, qDensity 0 (fun _=>1) (fun _=>0) x)) -
      (∫ x in Icc a b, nDensity 0 eta0 x) =
    -coeff 0*mass 0 eta0+holeCost0 := by
  have ha : a≤1 := a_lt_one.le
  have hb : 1≤b := by linarith [b_bounds.1]
  have hab := ha.trans hb
  have hec : ContinuousOn logEta (uIcc a 1) := by
    rw [uIcc_of_le ha]
    unfold logEta
    exact ((continuous_id.continuousOn.div_const a).log
      (fun x hx => (div_pos (a_pos.trans_le hx.1) a_pos).ne')).div_const L
  have hdc : ContinuousOn logD (uIcc a 1) := by
    rw [uIcc_of_le ha]
    unfold logD
    exact continuousOn_const.div (continuousOn_id.mul continuousOn_const)
      (fun x hx => (mul_pos (a_pos.trans_le hx.1) L_pos).ne')
  have id1 := local_ibp_cont logEta logD a 1
    (fun x hx => by rw [uIcc_of_le ha] at hx; exact physical_log_cutoff_derivative x (a_pos.trans_le hx.1)) hec hdc
  have id2 := local_ibp_cont (fun _=>1) (fun _=>0) 1 b
    (fun x _ => hasDerivAt_const x (1:ℝ)) continuousOn_const continuousOn_const
  simp only [boundaryPrimitive,physical_log_endpoint_a,physical_log_endpoint_one,physical_h_endpoint,
     zero_pow (by decide : (2:ℕ)≠0),one_pow,mul_zero,mul_one,sub_zero,zero_sub,costDensity] at id1 id2
  simp only [intervalIntegral.integral_zero,add_zero,zero_mul] at id2
  have split := physical_qn_and_mass_splits
  rw [intervalIntegral.integral_of_le hab, ←integral_Icc_eq_integral_Ioc] at split
  have cost : (∫ x in a..1, p 0 x*(h x)^2*(logD x)^2)=holeCost0 := by
    rw [intervalIntegral.integral_of_le ha,←integral_Icc_eq_integral_Ioc]
    rfl
  rw [cost] at id1
  unfold mass
  have hs1 := split.1
  have hs2 := split.2
  simp only [one_pow,mul_one] at hs2
  rw [intervalIntegral.integral_of_le hab, ←integral_Icc_eq_integral_Ioc] at hs2
  linarith [hs1,congrArg (fun z : ℝ => coeff 0*z) hs2,id1,id2]

theorem physical_log_trial_negative :
    ((∫ x in a..1, qDensity 0 logEta logD x) +
      (∫ x in 1..b, qDensity 0 (fun _=>1) (fun _=>0) x)) -
      (∫ x in Icc a b, nDensity 0 eta0 x)<0 := by
  rw [physical_qn_log_identity]
  have hc : coeff 0=(b-1)/b := by unfold coeff; norm_num
  rw [hc]
  convert all_explicit_trial_numerators_negative.1 using 1 <;> ring

#print axioms BaurAnnulus.physical_log_cutoff_derivative
#print axioms BaurAnnulus.physical_qn_and_mass_splits
#print axioms BaurAnnulus.physical_qn_log_identity
#print axioms BaurAnnulus.physical_log_trial_negative
end BaurAnnulus
