import MakMarkedLaw
import Mathlib.LinearAlgebra.Matrix.Trace
open Finset Matrix MeasureTheory

namespace MakWindow
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Exact finite physical resolvent loss. For the spanning-tree transfer
projection, expected trace is obtained by counting its actual marks; the
vertex-zero-mode correction is subtracted here, not hidden in the limit. -/
theorem finite_trace_loss (B : Matrix V E ℝ) (R : Matrix V V ℝ)
    (K : Matrix E E ℝ) (ε : ℝ)
    (hR : R * (B * B.transpose + ε • (1 : Matrix V V ℝ)) = 1) :
    trace (K - B.transpose * R * B) =
      ε * trace R + trace K - (Fintype.card V : ℝ) := by
  have h1 : R * (B * B.transpose) + ε • R = 1 := by
    simpa [Matrix.mul_add, Matrix.mul_smul] using hR
  have h2 := congrArg trace h1
  rw [trace_add, trace_smul, trace_one] at h2
  have h3 : trace (B.transpose * R * B) = trace (R * (B * B.transpose)) := by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [trace_sub, h3]
  change trace (R * (B * B.transpose)) + ε * trace R = (Fintype.card V : ℝ) at h2
  linarith

end MakWindow
