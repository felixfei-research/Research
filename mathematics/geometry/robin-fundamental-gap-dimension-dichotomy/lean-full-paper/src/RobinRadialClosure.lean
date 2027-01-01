import RobinHausdorffIndicator
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 600000
theorem radial_gauge_le_one (K : Region dim) {c : Point dim} (hc : c∈K.carrier) (x : Point dim) :
    radialGauge K c x≤1 ↔ c+x∈closure K.carrier := by
  let S := SharpSteklov.steklovCentered (closure K.carrier) c
  have hS : IsClosed S := (SharpSteklov.steklov_centered_compact K.compactClosure c).isClosed
  have H := gauge_le_one_iff_mem_closure (SharpSteklov.steklov_centered_convex K.convex.closure c)
    (SharpSteklov.steklov_centered_nhds (by rwa [K.interiorClosure])) (x:=x)
  change radialGauge K c x≤1 ↔ _
  rw [show radialGauge K c x=gauge S x from rfl,H,hS.closure_eq]
  unfold S SharpSteklov.steklovCentered
  rw [mem_vadd_set_iff_neg_vadd_mem]
  simp
theorem radial_mem_closure_iff (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    (θ : Sphere dim) {r : ℝ} (hr : 0≤r) :
    c+r•θ.val ∈ closure K.carrier ↔ r≤radialRadius K c θ := by
  rw [←radial_gauge_le_one K hc,radial_gauge_smul K c hr,radialRadius,←one_div]
  exact (le_div_iff₀ (radial_gauge_pos K hc (sphere_nonzero θ))).symm
theorem radial_radius_uniform_lower (K : Region dim) {c : Point dim} {r : ℝ} (hr : 0<r)
    (hb : ball c r⊆K.carrier) (θ : Sphere dim) : r≤radialRadius K c θ := by
  have hc : c∈K.carrier := hb (mem_ball_self hr)
  by_contra! h
  let s := (r+radialRadius K c θ)/2
  have hs : 0≤s := by dsimp [s];linarith [radial_radius_pos K hc θ]
  have hsr : s<r := by dsimp [s];linarith
  have hB : c+s•θ.val∈ball c r := by
    rw [mem_ball,dist_eq_norm,show c+s•θ.val-c=s•θ.val by abel,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg hs,sphere_norm,mul_one]
    exact hsr
  have H := (radial_mem_iff K hc θ hs).1 (hb hB)
  dsimp [s] at H
  linarith
theorem radial_radius_uniform_upper (K : Region dim) {c : Point dim} (hc : c∈K.carrier) {R : ℝ}
    (hR : ∀ z∈K.carrier,‖z-c‖≤R) (θ : Sphere dim) : radialRadius K c θ≤R := by
  have hC : closure K.carrier⊆closedBall c R := closure_minimal
    (fun z hz=>by rw [mem_closedBall,dist_eq_norm]; exact hR z hz) isClosed_closedBall
  have H := hC (frontier_subset_closure (radial_boundary_mem K hc θ))
  rw [mem_closedBall,dist_eq_norm,radialBoundary,show c+radialRadius K c θ • θ.val-c=radialRadius K c θ • θ.val by abel,
    norm_smul,Real.norm_eq_abs,abs_of_pos (radial_radius_pos K hc θ),sphere_norm,mul_one] at H
  exact H
#print axioms radial_mem_closure_iff
#print axioms radial_radius_uniform_lower
#print axioms radial_radius_uniform_upper
end RobinFull
