import RobinCapsuleBoundary
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Pointwise NNReal ENNReal InnerProductSpace
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 1700000
theorem supporting_ball_normal {dim:ℕ} [Nontrivial (Point dim)] (N:Point dim→L[ℝ]ℝ) (hN:‖N‖=1)
    (p z:Point dim) {ε:ℝ} (hε:0<ε) (hz:‖z-p‖=ε)
    (hSupport:∀ y∈closedBall p ε,N (y-z)≤0):N=innerSL ℝ (ε⁻¹ • (z-p)) := by
  let v:Point dim:=(InnerProductSpace.toDual ℝ (Point dim)).symm N
  have hv:‖v‖=1:=((InnerProductSpace.toDual ℝ (Point dim)).symm.norm_map N).trans hN
  have hV (x:Point dim):N x=⟪v,x⟫_ℝ:=(InnerProductSpace.toDual_symm_apply).symm
  have hY:p+ε•v∈closedBall p ε:=by rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hε,hv,mul_one]
  have H:=hSupport _ hY
  rw [show p+ε•v-z=ε•v-(z-p) by abel,hV,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,one_pow,mul_one] at H
  have H':⟪v,z-p⟫_ℝ≤ε:=by simpa [hv,hz] using real_inner_le_norm v (z-p)
  have hI:⟪v,z-p⟫_ℝ=ε:=le_antisymm H' (sub_nonpos.mp H)
  have hn:‖v-ε⁻¹•(z-p)‖^2=0:=by
    rw [norm_sub_sq_real,real_inner_smul_right,hI,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hε),hz,hv]
    field_simp
    ring
  have hEq:v=ε⁻¹•(z-p):=sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))
  ext x
  rw [hV,hEq]
  rfl
theorem capsule_outward_normal_ae (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2):
    ∀ᵐ z ∂surfaceMeasure (capsuleActualCentered d D ε hε hD),
      outwardCovector (capsuleActualRegion d D ε hε hD) 0 z=innerSL ℝ (capsuleNormal d D ε z) := by
  let K:=capsuleActualCentered d D ε hε hD
  have hS:=surface_covector_supports_all K.region K.inside
  have hN:=surface_covector_norm_one K.region K.inside
  have hF:=radial_surface_supported K
  filter_upwards [hS,hN,hF] with z hs hn hz
  let p:=onAxis d (capsuleClamp D ε (capsuleAxial d z))
  have hp:closedBall p ε⊆closure K.region.carrier:=by
    rw [←closure_ball p hε.ne']
    exact closure_mono (capsule_ball_in d (capsule_clamp_spec D ε _ hD.le).1)
  exact supporting_ball_normal _ hn p z hε (capsule_normal_frontier d hε hD hz) (fun y hy=>hs y (hp hy))
#print axioms supporting_ball_normal
#print axioms capsule_outward_normal_ae
end RobinFull
