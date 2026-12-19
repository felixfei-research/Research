import MakFinitePhysicalMatrix
import MakProjectionError

open Matrix Finset MeasureTheory
open scoped InnerProductSpace ENNReal
namespace MakWindow
open WiredTransfer
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem vertex_basis_expansion (v : L2 V) :
    (∑ j : V, (v j : ℝ) • vertexDelta j) = v := by
  ext i
  change (∑ j : V, (v j : ℝ) • vertexDelta j) i = v i
  simp only [lp.coeFn_sum,lp.coeFn_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    vertexDelta,lp.single_apply,Pi.single_apply,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [hji,Ne.symm hji]
  · simp

noncomputable def vertexRLinear (N : Network V E) (ε : ℝ) : L2 V →ₗ[ℝ] L2 V :=
  { toFun := vertexResolvent N ε
    map_add' := resolvent_add N ε
    map_smul' := resolvent_smul N ε }

theorem resolvent_incidence_mul (N : Network V E) (ε : ℝ) (i : V) (e : E) :
    (resolventMatrix N ε * incidenceMatrix N) i e =
      vertexResolvent N ε (incidence N e) i := by
  classical
  have he := congrArg (vertexRLinear N ε) (vertex_basis_expansion (incidence N e))
  rw [map_sum] at he
  simp only [map_smul] at he
  have hv := congrArg (fun x : L2 V => x i) he
  change (∑ j : V, (incidence N e j) • vertexResolvent N ε (vertexDelta j)) i =
    vertexResolvent N ε (incidence N e) i at hv
  simp only [lp.coeFn_sum,lp.coeFn_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hv
  rw [Matrix.mul_apply, ← hv]
  apply sum_congr rfl
  intro j _
  simp [resolventMatrix,incidenceMatrix,mul_comm]

theorem actual_regularizedMatrix (N : Network V E) {ε : ℝ} (hε : 0<ε) :
    (fun e f => regularizedKernel N ε e f : Matrix E E ℝ) =
      (incidenceMatrix N).transpose * resolventMatrix N ε * incidenceMatrix N := by
  ext e f
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp_rw [resolvent_incidence_mul]
  rw [regularized_kernel_is_transfer_current N hε, lp.inner_eq_tsum,tsum_fintype]
  apply sum_congr rfl
  intro i _
  simp [incidenceMatrix,mul_comm]

theorem actual_finite_loss_trace (N : Network V E) {ε : ℝ} (hε : 0<ε) :
    (∑ e, (wiredKernel N e e - regularizedKernel N ε e e)) =
      ε*trace (resolventMatrix N ε) + trace (fun e f => wiredKernel N e f : Matrix E E ℝ) -
        (Fintype.card V : ℝ) := by
  change trace ((fun e f => wiredKernel N e f : Matrix E E ℝ) -
    (fun e f => regularizedKernel N ε e f : Matrix E E ℝ)) = _
  rw [actual_regularizedMatrix N hε]
  exact finite_trace_loss _ _ _ _ (vertex_resolvent_matrix_left N hε)

end MakWindow
