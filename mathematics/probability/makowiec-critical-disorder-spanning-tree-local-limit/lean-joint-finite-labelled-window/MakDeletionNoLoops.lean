import MakRandomRootDeletion
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]
theorem actual_expected_vertex_deletion_no_loops (μ : Measure Ω) (o : Ω→V)
    (N : Ω→Network V E) (P : Ω→E→Prop) {ε : ℝ} (hε : 0<ε)
    (hMTP : (∫⁻ ω,∑' j,actualDeletedVertexMass N P ε ω (o ω) j ∂μ) =
      ∫⁻ ω,∑' i,actualDeletedVertexMass N P ε ω i (o ω) ∂μ) :
    (∫⁻ ω, ENNReal.ofReal (
      ⟪vertexDelta (o ω),vertexResolvent (subNetwork (N ω) (P ω)) ε (vertexDelta (o ω))⟫_ℝ -
      ⟪vertexDelta (o ω),vertexResolvent (N ω) ε (vertexDelta (o ω))⟫_ℝ) ∂μ) ≤
    ∫⁻ ω, ∑' e : {e // ¬P ω e}, (if (N ω).head e.val=(N ω).tail e.val then 0 else ENNReal.ofReal (2*(N ω).conductance e.val/ε^2)) *
        endpointShare ((N ω).head e.val) ((N ω).tail e.val) (o ω) ∂μ := by
  classical
  calc
    _ ≤ ∫⁻ ω,∑' j,actualDeletedVertexMass N P ε ω (o ω) j ∂μ := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [actualDeletedVertexMass_out]
      have h := physical_extended_deletion (subNetwork (N ω) (P ω))
        (subNetwork (N ω) fun e => ¬P ω e) hε (vertexDelta (o ω))
      rw [vertex_resolvent_split (N ω) (P ω) hε] at h
      exact h
    _ = _ := hMTP
    _ ≤ _ := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [actualDeletedVertexMass_in]
      apply ENNReal.tsum_le_tsum
      intro e
      apply mul_le_mul_right'
      by_cases he : (N ω).head e.val=(N ω).tail e.val
      · simp only [if_pos he]
        simp [edgeGrad, subNetwork, he]
      · rw [if_neg he]
        exact vertex_reverse_conductance_bound (subNetwork (N ω) (P ω))
          (subNetwork (N ω) fun f => ¬P ω f) hε e

theorem actual_expected_edge_deletion_no_loops (μ : Measure Ω) (o : Ω→V)
    (N : Ω→Network V E) (P : Ω→E→Prop) {ε : ℝ} (hε : 0<ε)
    (hMTP : (∫⁻ ω,∑' j,actualDeletedEdgeMass N P ε ω (o ω) j ∂μ) =
      ∫⁻ ω,∑' i,actualDeletedEdgeMass N P ε ω i (o ω) ∂μ) :
    (∫⁻ ω, actualIncidentRetainedLoss (N ω) (P ω) ε (o ω) ∂μ) ≤
    ∫⁻ ω, ∑' e : {e // ¬P ω e}, (if (N ω).head e.val=(N ω).tail e.val then 0 else ENNReal.ofReal (2*(N ω).conductance e.val/ε)) *
        endpointShare ((N ω).head e.val) ((N ω).tail e.val) (o ω) ∂μ := by
  classical
  calc
    _ ≤ ∫⁻ ω,∑' j,actualDeletedEdgeMass N P ε ω (o ω) j ∂μ := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [actualDeletedEdgeMass_out,actualIncidentRetainedLoss]
      apply ENNReal.tsum_le_tsum
      intro e
      have h := physical_extended_deletion (subNetwork (N ω) (P ω))
        (subNetwork (N ω) fun e => ¬P ω e) hε (incidence (N ω) e.val)
      rw [vertex_resolvent_split (N ω) (P ω) hε] at h
      exact mul_le_mul_left' h _
    _ = _ := hMTP
    _ ≤ _ := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [actualDeletedEdgeMass_in]
      apply ENNReal.tsum_le_tsum
      intro e
      apply mul_le_mul_right'
      by_cases he : (N ω).head e.val=(N ω).tail e.val
      · simp only [if_pos he]
        simp [edgeGrad, subNetwork, he]
      · rw [if_neg he]
        exact edge_reverse_conductance_bound (subNetwork (N ω) (P ω))
          (subNetwork (N ω) fun f => ¬P ω f) hε e

end MakWindow
