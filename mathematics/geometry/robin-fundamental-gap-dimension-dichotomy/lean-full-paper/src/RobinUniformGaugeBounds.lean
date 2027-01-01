import RobinHausdorffIndicator
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 800000
theorem centered_ball_subset (K : Region dim) {c : Point dim} {r : ℝ} (hb : ball c r⊆K.carrier) :
    ball (0:Point dim) r⊆SharpSteklov.steklovCentered (closure K.carrier) c := by
  intro x hx
  unfold SharpSteklov.steklovCentered
  rw [mem_vadd_set_iff_neg_vadd_mem]
  apply subset_closure
  apply hb
  rw [mem_ball] at hx ⊢
  simpa [dist_eq_norm,add_comm] using hx
theorem radial_gauge_upper (K : Region dim) {c : Point dim} {r : ℝ} (hr : 0<r) (hb : ball c r⊆K.carrier) (x : Point dim) :
    radialGauge K c x≤‖x‖/r := by
  have H := gauge_mono (absorbent_nhds_zero (ball_mem_nhds (0:Point dim) hr)) (centered_ball_subset K hb) x
  rwa [gauge_ball hr.le] at H
theorem radial_gauge_uniform_lip (K : Region dim) {c : Point dim} {r : ℝ} (hr : 0<r) (hb : ball c r⊆K.carrier) :
    LipschitzWith ⟨r⁻¹,inv_nonneg.mpr hr.le⟩ (radialGauge K c) := by
  have hc : c∈K.carrier := hb (mem_ball_self hr)
  let S := SharpSteklov.steklovCentered (closure K.carrier) c
  have hCv : Convex ℝ S := SharpSteklov.steklov_centered_convex K.convex.closure c
  have hAbs : Absorbent ℝ S := absorbent_nhds_zero (SharpSteklov.steklov_centered_nhds (by rwa [K.interiorClosure]))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,dist_eq_norm,abs_le]
  change -(r⁻¹*‖x-y‖)≤radialGauge K c x-radialGauge K c y ∧ _≤r⁻¹*‖x-y‖
  have H1 := gauge_add_le hCv hAbs y (x-y)
  have H2 := gauge_add_le hCv hAbs x (y-x)
  rw [show y+(x-y)=x by abel] at H1
  rw [show x+(y-x)=y by abel] at H2
  change radialGauge K c x≤radialGauge K c y+radialGauge K c (x-y) at H1
  change radialGauge K c y≤radialGauge K c x+radialGauge K c (y-x) at H2
  have H3 := radial_gauge_upper K hr hb (x-y)
  have H4 := radial_gauge_upper K hr hb (y-x)
  rw [norm_sub_rev y x] at H4
  constructor <;> nlinarith [H1,H2,H3,H4,div_eq_mul_inv ‖x-y‖ r]
theorem radial_gauge_deriv_uniform_ball (K : Region dim) {c : Point dim} {r : ℝ} (hr : 0<r) (hb : ball c r⊆K.carrier) (x : Point dim) :
    ‖fderiv ℝ (radialGauge K c) x‖≤r⁻¹ :=
  norm_fderiv_le_of_lipschitz ℝ (radial_gauge_uniform_lip K hr hb)
#print axioms centered_ball_subset
#print axioms radial_gauge_upper
#print axioms radial_gauge_uniform_lip
#print axioms radial_gauge_deriv_uniform_ball
end RobinFull
