import RobinSliceEnergySlope
noncomputable section
open Set Filter Real
open scoped Topology
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 850000
theorem slice_mu_strictAnti {β : ℝ} (hβ : 0<β) : StrictAntiOn (sliceUnitMu β) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · intro w hw
    exact (slice_unit_mu_deriv hβ hw).continuousAt.continuousWithinAt
  · intro w hw
    rw [interior_Ioi] at hw
    have hM:=slice_unit_mu_pos hβ hw
    have hL:=(slice_unit_mu_log_slope hβ hw).1
    have H:=(le_div_iff₀ hM).mp hL
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.le) (le_of_not_gt hn)
    linarith
theorem slice_mu_width_mul_monotone {β : ℝ} (hβ : 0<β) :
    AntitoneOn (fun w=>w*sliceUnitMu β w) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · intro w hw
    exact (continuousAt_id.mul (slice_unit_mu_deriv hβ hw).continuousAt).continuousWithinAt
  · intro w hw
    rw [interior_Ioi] at hw
    exact ((hasDerivAt_id w).mul (slice_unit_mu_deriv hβ hw)).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Ioi] at hw
    have H : HasDerivAt (fun t=>t*sliceUnitMu β t) (1*sliceUnitMu β w+w*(sliceUnitMu β w / w * (2*(w*β/2)/((evenRoot (w*β/2))^2+w*β/2+(w*β/2)^2)-2))) w:= (hasDerivAt_id w).mul (slice_unit_mu_deriv hβ hw)
    rw [H.deriv]
    simp only [id_eq,one_mul]
    have hM:=slice_unit_mu_pos hβ hw
    have hL:= (le_div_iff₀ hM).mp (slice_unit_mu_log_slope hβ hw).1
    rw [(slice_unit_mu_deriv hβ hw).deriv] at hL
    linarith
theorem slice_mu_width_sq_monotone {β : ℝ} (hβ : 0<β) :
    MonotoneOn (fun w=>w^2*sliceUnitMu β w) (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · intro w hw
    exact ((continuousAt_id.pow 2).mul (slice_unit_mu_deriv hβ hw).continuousAt).continuousWithinAt
  · intro w hw
    rw [interior_Ioi] at hw
    exact (((hasDerivAt_id w).pow 2).mul (slice_unit_mu_deriv hβ hw)).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Ioi] at hw
    have HD:=(((hasDerivAt_id w).pow 2).mul (slice_unit_mu_deriv hβ hw)).deriv
    change deriv (fun t=>t^2*sliceUnitMu β t) w=_ at HD
    rw [HD]
    simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,id_eq,mul_one,Pi.pow_apply]
    have hM:=slice_unit_mu_pos hβ hw
    have hU:=(div_le_iff₀ hM).mp (slice_unit_mu_log_slope hβ hw).2
    rw [(slice_unit_mu_deriv hβ hw).deriv] at hU
    have H := mul_nonneg hw.le (sub_nonneg.mpr hU)
    nlinarith only [H]
theorem slice_mu_width_comparison {β v w : ℝ} (hβ : 0<β) (hv : 0<v) (hvw : v≤w) :
    w/v*sliceUnitMu β w≤sliceUnitMu β v ∧ sliceUnitMu β v≤(w/v)^2*sliceUnitMu β w := by
  have hw:=hv.trans_le hvw
  have H1:=slice_mu_width_mul_monotone hβ (show v∈Ioi 0 from hv) (show w∈Ioi 0 from hw) hvw
  have H2:=slice_mu_width_sq_monotone hβ (show v∈Ioi 0 from hv) (show w∈Ioi 0 from hw) hvw
  constructor
  · calc
      w/v*sliceUnitMu β w = (w*sliceUnitMu β w)/v := by ring
      _ ≤ sliceUnitMu β v := (div_le_iff₀ hv).mpr (by simpa [mul_comm] using H1)
  · rw [div_pow,div_mul_eq_mul_div]
    exact (le_div_iff₀ (sq_pos_of_pos hv)).mpr (by simpa [mul_comm] using H2)
#print axioms slice_mu_strictAnti
#print axioms slice_mu_width_mul_monotone
#print axioms slice_mu_width_sq_monotone
#print axioms slice_mu_width_comparison
end RobinFull
