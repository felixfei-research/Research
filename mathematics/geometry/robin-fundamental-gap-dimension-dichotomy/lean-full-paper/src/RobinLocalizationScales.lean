import RobinAlignedPotentialRadius
import RobinSliceRootBounds
noncomputable section
open Set Filter Real
open scoped Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1200000
theorem aligned_localization_scales (K : ℕ→DiameterAlignedBody) (β : ℕ→ℝ)
    (hβ : ∀ n,0<β n)
    (hE : Tendsto (fun n=>alignedThickness (K n)) atTop (𝓝 0))
    (hν : Tendsto (fun n=>alignedThreshold (K n) (β n)) atTop atTop) :
    Tendsto (fun n=>alignedThickness (K n)/alignedLocalizationRadius (K n) (β n)) atTop (𝓝 0) ∧
    Tendsto (fun n=>(alignedLocalizationRadius (K n) (β n))^2*alignedThreshold (K n) (β n)) atTop atTop := by
  let e (n:ℕ):=alignedThickness (K n)
  let r (n:ℕ):=alignedLocalizationRadius (K n) (β n)
  let ν (n:ℕ):=alignedThreshold (K n) (β n)
  have he (n:ℕ):0<e n:=(aligned_thickness_spec (K n)).2.1
  have hr (n:ℕ):0<r n:=aligned_localization_radius_pos (K n) (hβ n)
  have hν0 (n:ℕ):0<ν n:=aligned_threshold_pos (K n) (hβ n)
  have hUpper (n:ℕ):ν n≤π^2/(e n)^2:=(slice_mu_threshold_bounds (hβ n) (he n)).2
  have hC : ∀ᶠ n in atTop,1/512≤ν n*(r n)^3:=(hν.eventually_ge_atTop 1).mono fun n hn=>aligned_localization_radius_cubic (K n) (hβ n) hn
  have hCube : ∀ᶠ n in atTop,(e n/r n)^3≤512*π^2*e n := by
    filter_upwards [hC] with n hn
    have h1:=mul_le_mul_of_nonneg_right (hUpper n) (pow_nonneg (hr n).le 3)
    have h2:=hn.trans h1
    rw [div_mul_eq_mul_div] at h2
    have h3:=(le_div_iff₀ (sq_pos_of_pos (he n))).mp h2
    rw [div_pow,div_le_iff₀ (pow_pos (hr n) 3)]
    nlinarith [mul_nonneg (he n).le (show 0≤512*π^2*(r n)^3-(e n)^2 by linarith)]
  constructor
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    have H:Tendsto (fun n=>512*π^2*e n) atTop (𝓝 0):=by simpa using hE.const_mul (512*π^2)
    filter_upwards [hCube,H.eventually_lt_const (show 0<δ^3 by positivity)] with n hn hD
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (he n).le (hr n).le)]
    exact (pow_lt_pow_iff_left₀ (div_nonneg (he n).le (hr n).le) hδ.le (by norm_num : (3:ℕ)≠0)).mp (hn.trans_lt hD)
  · rw [Filter.tendsto_atTop]
    intro M
    filter_upwards [hC,hν.eventually_ge_atTop (512^2*(max M 0)^3)] with n hn hN
    have hS : (1/512:ℝ)^2≤(ν n*(r n)^3)^2:=pow_le_pow_left₀ (by norm_num) hn 2
    have hL:=mul_le_mul_of_nonneg_left hS (hν0 n).le
    have hR : (max M 0)^3≤((r n)^2*ν n)^3:=by
      have H : (max M 0)^3≤ν n*(1/512:ℝ)^2:=by nlinarith
      convert H.trans hL using 1;ring
    exact (le_max_left M 0).trans ((pow_le_pow_iff_left₀ (le_max_right M 0) (mul_nonneg (sq_nonneg (r n)) (hν0 n).le) (by norm_num : (3:ℕ)≠0)).mp hR)
#print axioms aligned_localization_scales
end RobinFull
