import MakExtendedDeletion
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open scoped ENNReal InnerProductSpace
open MeasureTheory
namespace MakWindow
open WiredTransfer
variable {V E F Ω : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [MeasurableSpace Ω]

noncomputable def endpointShare (u v i : V) : ℝ≥0∞ :=
  (if i=u then (1/2:ℝ≥0∞) else 0) + (if i=v then (1/2:ℝ≥0∞) else 0)

theorem endpointShare_sum (u v : V) : (∑' i, endpointShare u v i) = 1 := by
  simp [endpointShare, ENNReal.tsum_add, ENNReal.inv_two_add_inv_two]

/-- A genuine vertex-to-vertex equivariant mass transport, obtained by splitting
each destination edge's incoming mass between its two actual endpoints. -/
noncomputable def vertexToDeleted (M : Ω → Network V F)
    (a : Ω → V → F → ℝ≥0∞) (ω : Ω) (i j : V) : ℝ≥0∞ :=
  ∑' e, a ω i e * endpointShare ((M ω).head e) ((M ω).tail e) j

theorem vertexToDeleted_out (M : Ω → Network V F)
    (a : Ω → V → F → ℝ≥0∞) (ω : Ω) (i : V) :
    (∑' j, vertexToDeleted M a ω i j) = ∑' e, a ω i e := by
  unfold vertexToDeleted
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, endpointShare_sum, mul_one]

theorem vertexToDeleted_in (M : Ω → Network V F)
    (a : Ω → V → F → ℝ≥0∞) (ω : Ω) (j : V) :
    (∑' i, vertexToDeleted M a ω i j) =
      ∑' e, (∑' i, a ω i e) * endpointShare ((M ω).head e) ((M ω).tail e) j := by
  unfold vertexToDeleted
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_right]

noncomputable def vertexDeleteCost (N : Ω → Network V E) (M : Ω → Network V F)
    (ε : ℝ) (ω : Ω) (i : V) (e : F) : ℝ≥0∞ :=
  ENNReal.ofReal ((edgeGrad (M ω) (vertexResolvent (N ω) ε (vertexDelta i)) e)^2)

/-- Actual rooted vertex deletion estimate. The supplied identity is only the
usual mass-transport axiom specialized to the explicitly constructed
equivariant nonnegative vertex-to-vertex mass; the error bound is derived. -/
theorem expected_vertex_delete (μ : Measure Ω) (root : Ω → V)
    (N : Ω → Network V E) (M : Ω → Network V F) {ε : ℝ} (hε : 0<ε)
    (hMTP :
      (∫⁻ ω, ∑' j, vertexToDeleted M (vertexDeleteCost N M ε) ω (root ω) j ∂μ) =
      ∫⁻ ω, ∑' i, vertexToDeleted M (vertexDeleteCost N M ε) ω i (root ω) ∂μ) :
    (∫⁻ ω, ENNReal.ofReal (
      ⟪vertexDelta (root ω), vertexResolvent (N ω) ε (vertexDelta (root ω))⟫_ℝ -
      ⟪vertexDelta (root ω), vertexResolvent (unionNetwork (N ω) (M ω)) ε (vertexDelta (root ω))⟫_ℝ) ∂μ)
      ≤ ∫⁻ ω, ∑' e, ENNReal.ofReal (2*(M ω).conductance e/ε^2) *
        endpointShare ((M ω).head e) ((M ω).tail e) (root ω) ∂μ := by
  calc
    _ ≤ ∫⁻ ω, ∑' e, vertexDeleteCost N M ε ω (root ω) e ∂μ :=
      lintegral_mono fun ω => physical_extended_deletion (N ω) (M ω) hε (vertexDelta (root ω))
    _ = ∫⁻ ω, ∑' i, vertexToDeleted M (vertexDeleteCost N M ε) ω i (root ω) ∂μ := by
      simpa only [vertexToDeleted_out] using hMTP
    _ ≤ _ := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [vertexToDeleted_in]
      exact ENNReal.tsum_le_tsum fun e => mul_le_mul_right'
        (vertex_reverse_conductance_bound (N ω) (M ω) hε e) _
end MakWindow
