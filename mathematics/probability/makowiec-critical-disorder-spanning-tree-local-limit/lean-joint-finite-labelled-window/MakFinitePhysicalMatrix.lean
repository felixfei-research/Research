import MakTrueFiniteTree
import MakResolventEnergy

open Matrix Finset
open scoped InnerProductSpace ENNReal
namespace MakWindow
open WiredTransfer
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

noncomputable def incidenceMatrix (N : Network V E) : Matrix V E ℝ :=
  fun i e => incidence N e i

noncomputable def resolventMatrix (N : Network V E) (ε : ℝ) : Matrix V V ℝ :=
  fun i j => vertexResolvent N ε (vertexDelta j) i

theorem incidence_column_eq (N : Network V E) (i : V) (e : E) :
    incidenceMatrix N i e = edgeColumn N i e := by
  unfold incidenceMatrix
  rw [← edge_basis_pairing (incidence N e) i,real_inner_comm,incidence_pairing]
  rfl

theorem vertex_resolvent_matrix_right (N : Network V E) {ε : ℝ} (hε : 0<ε) :
    (incidenceMatrix N * (incidenceMatrix N).transpose + ε • 1) *
      resolventMatrix N ε = 1 := by
  classical
  ext i j
  let u := vertexResolvent N ε (vertexDelta j)
  let w := (vertexLifted N ε (vertexDelta j)).snd
  have h := vertex_resolvent_weak N hε (vertexDelta j) _ (edgeColumn_pair N i)
  change ε*⟪u,vertexDelta i⟫_ℝ+⟪w,edgeColumn N i⟫_ℝ=⟪vertexDelta j,vertexDelta i⟫_ℝ at h
  rw [← real_inner_comm u (vertexDelta i), ← real_inner_comm (vertexDelta j) (vertexDelta i),
    edge_basis_pairing, edge_basis_pairing, lp.inner_eq_tsum, tsum_fintype] at h
  have hA : (incidenceMatrix N * (incidenceMatrix N).transpose * resolventMatrix N ε) i j =
      ∑ e, edgeColumn N i e * w e := by
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    apply sum_congr rfl
    intro e _
    rw [incidence_column_eq,Matrix.mul_apply]
    congr 1
    have hw := (vertex_resolvent_in_graph N ε (vertexDelta j)) e
    change w e = edgeGrad N u e at hw
    rw [hw,←incidence_pairing,lp.inner_eq_tsum,tsum_fintype]
    apply sum_congr rfl
    intro k _
    simp [incidenceMatrix,resolventMatrix,u,mul_comm]
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.add_apply,hA]
  change (∑ e, edgeColumn N i e * w e)+ε*u i = _
  rw [Matrix.one_apply]
  rw [show (if i=j then (1:ℝ) else 0) = vertexDelta j i from by
    simp [vertexDelta,lp.single_apply,Pi.single_apply,eq_comm]]
  simpa only [RCLike.inner_apply,conj_trivial,add_comm] using h

theorem vertex_resolvent_matrix_left (N : Network V E) {ε : ℝ} (hε : 0<ε) :
    resolventMatrix N ε *
      (incidenceMatrix N * (incidenceMatrix N).transpose + ε • 1) = 1 := by
  have ht := congrArg Matrix.transpose (vertex_resolvent_matrix_right N hε)
  rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul,
    Matrix.transpose_one] at ht
  have hs : (resolventMatrix N ε).transpose = resolventMatrix N ε := by
    ext i j
    change vertexResolvent N ε (vertexDelta i) j = vertexResolvent N ε (vertexDelta j) i
    rw [← edge_basis_pairing _ j, ← edge_basis_pairing _ i]
    exact resolvent_symm N hε _ _
  simpa [hs] using ht
end MakWindow
