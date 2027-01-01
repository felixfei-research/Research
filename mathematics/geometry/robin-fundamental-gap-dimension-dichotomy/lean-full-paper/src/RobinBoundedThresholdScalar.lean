import RobinAlignedThickness
import RobinSliceRootBounds
noncomputable section
open Set Filter Real
open scoped Topology
namespace RobinFull
set_option maxHeartbeats 800000
theorem slice_mu_beta_ratio_bound {β e M : ℝ} (hβ : 0≤β) (he : 0<e) (hM : 0≤M)
    (h : sliceUnitMu β e≤M) (hsmall : M*e^2<1) : β/e≤2*M := by
  rcases hβ.eq_or_lt with hz|hp
  · rw [←hz,zero_div]
    positivity
  · have H:= (slice_mu_threshold_bounds hp he).1.trans h
    have H':= (div_le_iff₀ (sq_pos_of_pos he)).mp H
    have hP : e*β/2<1 := by
      by_contra hn
      rw [min_eq_right (le_of_not_gt hn)] at H'
      linarith
    rw [min_eq_left hP.le] at H'
    apply (div_le_iff₀ he).mpr
    apply (le_of_mul_le_mul_left _ he)
    nlinarith only [H']
theorem bounded_threshold_ratio_eventual (β e : ℕ→ℝ) (M : ℝ)
    (hβ : ∀ n,0≤β n) (he : ∀ n,0<e n) (hM : 0≤M) (h : ∀ n,sliceUnitMu (β n) (e n)≤M)
    (hE : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ n in atTop,β n/e n≤2*M := by
  have H : Tendsto (fun n=>M*(e n)^2) atTop (𝓝 0) := by simpa using (hE.pow 2).const_mul M
  filter_upwards [H.eventually_lt_const zero_lt_one] with n hn
  exact slice_mu_beta_ratio_bound (hβ n) (he n) hM (h n) hn
#print axioms slice_mu_beta_ratio_bound
#print axioms bounded_threshold_ratio_eventual
end RobinFull
