import MakSignedVisibility
open MeasureTheory Filter Finset
open scoped ENNReal Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

theorem incidence_loop_zero (N : Network V E) (e : E) (he : N.head e=N.tail e) :
    incidence N e=0 := by
  simp [incidence,he]

theorem regularized_loop_zero_diag (N : Network V E) {ε : ℝ} (hε : 0<ε) (e : E)
    (he : N.head e=N.tail e) : regularizedKernel N ε e e=0 := by
  rw [regularized_kernel_is_transfer_current _ hε,incidence_loop_zero N e he]
  simp

theorem wired_loop_zero_diag (N : Network V E) (e : E) (he : N.head e=N.tail e) :
    wiredKernel N e e=0 := by
  have h : Tendsto (fun k => regularizedKernel N (εSeq k) e e) atTop (𝓝 (wiredKernel N e e)) :=
    ((((vertexEval E e).continuous.continuousAt).tendsto.comp
      (wired_transfer_strong_limit N (vertexDelta e))).comp εSeq_tendsto)
  have heq : (fun k => regularizedKernel N (εSeq k) e e) = fun _ : ℕ => (0:ℝ) :=
    funext fun k => regularized_loop_zero_diag N (εSeq_pos k) e he
  rw [heq] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem finite_projection_incident_sum_loopless [Fintype V] [Fintype E]
    (N : Network V E) {ε : ℝ} (hε : 0<ε) :
    ∑ v, incidentProjectionLoss N ε v =
      2*∑ e, ENNReal.ofReal (wiredKernel N e e-regularizedKernel N ε e e) := by
  classical
  unfold incidentProjectionLoss
  simp_rw [tsum_fintype]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro e _
  have he (v : V) :
      (if N.head e=v ∨ N.tail e=v then
        ENNReal.ofReal (wiredKernel N e e-regularizedKernel N ε e e) else 0) =
      (if N.head e=v then ENNReal.ofReal (wiredKernel N e e-regularizedKernel N ε e e) else 0) +
      (if N.tail e=v then ENNReal.ofReal (wiredKernel N e e-regularizedKernel N ε e e) else 0) := by
    by_cases h : N.head e=N.tail e
    · simp [wired_loop_zero_diag N e h,regularized_loop_zero_diag N hε e h]
    · by_cases hh : N.head e=v <;> by_cases ht : N.tail e=v <;> simp [hh,ht]
      exact (h (hh.trans ht.symm)).elim
  simp_rw [he]
  rw [sum_add_distrib]
  simp [sum_ite_eq,two_mul]

end MakWindow
