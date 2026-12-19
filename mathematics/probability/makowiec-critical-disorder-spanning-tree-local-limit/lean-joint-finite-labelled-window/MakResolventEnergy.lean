import MakGraphVariational
open scoped InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

theorem resolvent_symm (N : Network V E) {ε : ℝ} (hε : 0<ε) (x y : L2 V) :
    ⟪x,vertexResolvent N ε y⟫_ℝ = ⟪y,vertexResolvent N ε x⟫_ℝ := by
  have hx := vertex_resolvent_weak N hε x _ (vertex_resolvent_in_graph N ε y)
  have hy := vertex_resolvent_weak N hε y _ (vertex_resolvent_in_graph N ε x)
  change ε*⟪vertexResolvent N ε x,vertexResolvent N ε y⟫_ℝ +
    ⟪(vertexLifted N ε x).snd,(vertexLifted N ε y).snd⟫_ℝ =
    ⟪x,vertexResolvent N ε y⟫_ℝ at hx
  change ε*⟪vertexResolvent N ε y,vertexResolvent N ε x⟫_ℝ +
    ⟪(vertexLifted N ε y).snd,(vertexLifted N ε x).snd⟫_ℝ =
    ⟪y,vertexResolvent N ε x⟫_ℝ at hy
  rw [← hx, ← hy, real_inner_comm (vertexResolvent N ε x), real_inner_comm (vertexLifted N ε x).snd]

theorem resolvent_energy (N : Network V E) {ε : ℝ} (hε : 0<ε) (x : L2 V) :
    ‖vertexResolvent N ε x‖ ≤ ‖x‖ / ε ∧
      ‖(vertexLifted N ε x).snd‖^2 ≤ ‖x‖^2 / ε := by
  let u := vertexResolvent N ε x
  let w := (vertexLifted N ε x).snd
  have h := vertex_resolvent_weak N hε x _ (vertex_resolvent_in_graph N ε x)
  change ε*⟪u,u⟫_ℝ + ⟪w,w⟫_ℝ = ⟪x,u⟫_ℝ at h
  simp_rw [real_inner_self_eq_norm_sq] at h
  have hc := real_inner_le_norm x u
  have hn : ‖u‖ ≤ ‖x‖ / ε := by
    by_cases hu : ‖u‖ = 0
    · rw [hu]
      positivity
    apply (le_div_iff₀ hε).mpr
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu))
    nlinarith [sq_nonneg ‖w‖]
  refine ⟨hn,?_⟩
  have hx := mul_le_mul_of_nonneg_left hn (norm_nonneg x)
  change ‖w‖^2 ≤ ‖x‖^2 / ε
  rw [←mul_div_assoc, ←pow_two] at hx
  nlinarith [mul_nonneg hε.le (sq_nonneg ‖u‖)]

theorem deletion_vertex_reversal_pointwise {F : Type*} [DecidableEq F]
    (N : Network V E) (M : Network V F) {ε : ℝ} (hε : 0<ε)
    (i : V) (e : F) :
    edgeGrad M (vertexResolvent N ε (vertexDelta i)) e =
      vertexResolvent N ε (incidence M e) i := by
  rw [← incidence_pairing, resolvent_symm N hε, edge_basis_pairing]

theorem deletion_edge_reversal_pointwise {F : Type*} [DecidableEq F]
    (N : Network V E) (M : Network V F) {ε : ℝ} (hε : 0<ε)
    (i : E) (e : F) :
    edgeGrad M (vertexResolvent N ε (incidence N i)) e =
      (vertexLifted N ε (incidence M e)).snd i := by
  rw [← incidence_pairing, resolvent_symm N hε, incidence_pairing]
  exact ((vertex_resolvent_in_graph N ε (incidence M e)) i).symm
end MakWindow
