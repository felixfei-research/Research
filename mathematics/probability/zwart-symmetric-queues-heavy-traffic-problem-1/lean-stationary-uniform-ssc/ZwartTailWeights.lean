import ZwartStationaryBounds
import ZwartDyadic
open Finset
open scoped BigOperators
namespace ZwartStationary
variable {I : Type*} [DecidableEq I]

theorem tail_weights (X : Trace I) {r b t : ℝ} (hr : 0 ≤ r)
    (hR : ∀ i ∈ X.active t, X.residual i t ≤ r)
    (J : ℕ) (hJ : ZwartDyadic.K r J ≤ b) :
    X.bigMass b t ≤ ∑ j ∈ range J, (2 * ZwartDyadic.K r (j+1)) *
      ((X.post (ZwartDyadic.K r (j+1)) t).card : ℝ) := by
  classical
  let R : X.active t → ℝ := fun i => X.residual i t
  have h := ZwartDyadic.queue_tail R hr (fun i => hR i i.property) J hJ
  calc
    _ = ∑ i : X.active t, if b < R i then R i else 0 := by
      unfold Trace.bigMass
      exact (sum_coe_sort _ _).symm
    _ ≤ ∑ j ∈ range J, 2 * ZwartDyadic.K r (j + 1) *
        ∑ i : X.active t, if ZwartDyadic.K r (j + 1) < R i then (1:ℝ) else 0 := h
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      congr 1
      let K := ZwartDyadic.K r (j+1)
      change (∑ i : X.active t, if K < X.residual (i : I) t then (1:ℝ) else 0) = _
      rw [sum_coe_sort (X.active t) (fun i => if K < X.residual i t then (1:ℝ) else 0)]
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      congr 1
      apply congrArg Finset.card
      ext i
      simp only [mem_filter, Trace.post, Trace.active]
      tauto

end ZwartStationary
