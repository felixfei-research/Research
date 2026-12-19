import WiredVertexResolvent
open scoped InnerProductSpace
namespace MakWindow
open WiredTransfer

variable {V E F : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq F]

noncomputable def objective (ε : ℝ) (x : L2 V) (z : L2 V × L2 E) : ℝ :=
  2*⟪x,z.1⟫_ℝ - ε*‖z.1‖^2 - ‖z.2‖^2

theorem vertex_objective_correction (N : Network V E) {ε : ℝ} (hε : 0<ε)
    (x : L2 V) (z : L2 V×L2 E) (hz : z∈graph N) :
    ⟪x,vertexResolvent N ε x⟫_ℝ-objective ε x z =
      ε*‖vertexResolvent N ε x-z.1‖^2 + ‖(vertexLifted N ε x).snd-z.2‖^2 := by
  have h0 := vertex_resolvent_weak N hε x _ (vertex_resolvent_in_graph N ε x)
  have h1 := vertex_resolvent_weak N hε x z hz
  change ε*⟪vertexResolvent N ε x,vertexResolvent N ε x⟫_ℝ +
    ⟪(vertexLifted N ε x).snd,(vertexLifted N ε x).snd⟫_ℝ =
    ⟪x,vertexResolvent N ε x⟫_ℝ at h0
  simp_rw [real_inner_self_eq_norm_sq] at h0
  unfold objective
  rw [norm_sub_sq_real, norm_sub_sq_real]
  linear_combination -h0 + 2*h1

theorem objective_le_vertex_resolvent (N : Network V E) {ε : ℝ} (hε : 0<ε)
    (x : L2 V) (z : L2 V×L2 E) (hz : z∈graph N) :
    objective ε x z ≤ ⟪x,vertexResolvent N ε x⟫_ℝ := by
  have h := vertex_objective_correction N hε x z hz
  linarith [add_nonneg (mul_nonneg hε.le (sq_nonneg ‖vertexResolvent N ε x-z.1‖))
    (sq_nonneg ‖(vertexLifted N ε x).snd-z.2‖)]

theorem objective_at_vertex_resolvent (N : Network V E) {ε : ℝ} (hε : 0<ε)
    (x : L2 V) :
    objective ε x (vertexResolvent N ε x,(vertexLifted N ε x).snd) =
      ⟪x,vertexResolvent N ε x⟫_ℝ := by
  have h := vertex_objective_correction N hε x _ (vertex_resolvent_in_graph N ε x)
  simpa using (sub_eq_zero.mp (h.trans (by simp))).symm

end MakWindow
