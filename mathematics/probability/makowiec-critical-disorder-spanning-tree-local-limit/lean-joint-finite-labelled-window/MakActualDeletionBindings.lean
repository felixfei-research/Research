import MakDegreeCutNetwork
import MakEndpointTransport
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]

noncomputable def actualDeletedVertexMass (N : Ω→Network V E) (P : Ω→E→Prop)
    (ε : ℝ) (ω : Ω) (i j : V) : ℝ≥0∞ :=
  ∑' e : {e // ¬P ω e},
    ENNReal.ofReal ((edgeGrad (N ω)
      (vertexResolvent (subNetwork (N ω) (P ω)) ε (vertexDelta i)) e.val)^2) *
      endpointShare ((N ω).head e.val) ((N ω).tail e.val) j

theorem actualDeletedVertexMass_out (N : Ω→Network V E) (P : Ω→E→Prop)
    (ε : ℝ) (ω : Ω) (i : V) :
    (∑' j, actualDeletedVertexMass N P ε ω i j) =
      ∑' e : {e // ¬P ω e}, ENNReal.ofReal ((edgeGrad (N ω)
        (vertexResolvent (subNetwork (N ω) (P ω)) ε (vertexDelta i)) e.val)^2) := by
  unfold actualDeletedVertexMass
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left,endpointShare_sum,mul_one]

theorem actualDeletedVertexMass_in (N : Ω→Network V E) (P : Ω→E→Prop)
    (ε : ℝ) (ω : Ω) (j : V) :
    (∑' i, actualDeletedVertexMass N P ε ω i j) =
      ∑' e : {e // ¬P ω e}, (∑' i, ENNReal.ofReal ((edgeGrad (N ω)
        (vertexResolvent (subNetwork (N ω) (P ω)) ε (vertexDelta i)) e.val)^2)) *
          endpointShare ((N ω).head e.val) ((N ω).tail e.val) j := by
  unfold actualDeletedVertexMass
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_right]

/-- Real original/resolved cutoff comparison for a random subset of the
same physical bonds. The deleted space is the actual complementary subtype,
which may change with the environment. No dummy conductance is inserted. -/
theorem actual_expected_vertex_deletion (μ : Measure Ω) (o : Ω→V)
    (N : Ω→Network V E) (P : Ω→E→Prop) {ε : ℝ} (hε : 0<ε)
    (hMTP : (∫⁻ ω,∑' j,actualDeletedVertexMass N P ε ω (o ω) j ∂μ) =
      ∫⁻ ω,∑' i,actualDeletedVertexMass N P ε ω i (o ω) ∂μ) :
    (∫⁻ ω, ENNReal.ofReal (
      ⟪vertexDelta (o ω),vertexResolvent (subNetwork (N ω) (P ω)) ε (vertexDelta (o ω))⟫_ℝ -
      ⟪vertexDelta (o ω),vertexResolvent (N ω) ε (vertexDelta (o ω))⟫_ℝ) ∂μ) ≤
    ∫⁻ ω, ∑' e : {e // ¬P ω e}, ENNReal.ofReal (2*(N ω).conductance e.val/ε^2) *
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
      exact ENNReal.tsum_le_tsum fun e => mul_le_mul_right'
        (vertex_reverse_conductance_bound (subNetwork (N ω) (P ω))
          (subNetwork (N ω) fun e => ¬P ω e) hε e) _
noncomputable def actualDeletedEdgeMass (N : Ω→Network V E) (P : Ω→E→Prop)
    (ε : ℝ) (ω : Ω) (i j : V) : ℝ≥0∞ :=
  ∑' f : {e // P ω e},
    endpointShare ((N ω).head f.val) ((N ω).tail f.val) i *
    ∑' e : {e // ¬P ω e}, ENNReal.ofReal ((edgeGrad (N ω)
      (vertexResolvent (subNetwork (N ω) (P ω)) ε (incidence (N ω) f.val)) e.val)^2) *
      endpointShare ((N ω).head e.val) ((N ω).tail e.val) j

theorem actualDeletedEdgeMass_out (N : Ω→Network V E) (P : Ω→E→Prop)
    (ε : ℝ) (ω : Ω) (i : V) :
    (∑' j, actualDeletedEdgeMass N P ε ω i j) =
    ∑' f : {e // P ω e}, endpointShare ((N ω).head f.val) ((N ω).tail f.val) i *
      ∑' e : {e // ¬P ω e}, ENNReal.ofReal ((edgeGrad (N ω)
        (vertexResolvent (subNetwork (N ω) (P ω)) ε (incidence (N ω) f.val)) e.val)^2) := by
  unfold actualDeletedEdgeMass
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  congr 1
  funext f
  congr 1
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left,endpointShare_sum,mul_one]

theorem actualDeletedEdgeMass_in (N : Ω→Network V E) (P : Ω→E→Prop)
    (ε : ℝ) (ω : Ω) (j : V) :
    (∑' i, actualDeletedEdgeMass N P ε ω i j) =
      ∑' e : {e // ¬P ω e}, (∑' f : {e // P ω e}, ENNReal.ofReal ((edgeGrad (N ω)
        (vertexResolvent (subNetwork (N ω) (P ω)) ε (incidence (N ω) f.val)) e.val)^2)) *
        endpointShare ((N ω).head e.val) ((N ω).tail e.val) j := by
  unfold actualDeletedEdgeMass
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_right,endpointShare_sum,one_mul]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_right]

noncomputable def actualIncidentRetainedLoss (N : Network V E) (P : E→Prop)
    (ε : ℝ) (o : V) : ℝ≥0∞ :=
  ∑' f : {e // P e}, endpointShare (N.head f.val) (N.tail f.val) o *
    ENNReal.ofReal (
      ⟪incidence N f.val,vertexResolvent (subNetwork N P) ε (incidence N f.val)⟫_ℝ -
      ⟪incidence N f.val,vertexResolvent N ε (incidence N f.val)⟫_ℝ)

theorem actual_expected_edge_deletion (μ : Measure Ω) (o : Ω→V)
    (N : Ω→Network V E) (P : Ω→E→Prop) {ε : ℝ} (hε : 0<ε)
    (hMTP : (∫⁻ ω,∑' j,actualDeletedEdgeMass N P ε ω (o ω) j ∂μ) =
      ∫⁻ ω,∑' i,actualDeletedEdgeMass N P ε ω i (o ω) ∂μ) :
    (∫⁻ ω, actualIncidentRetainedLoss (N ω) (P ω) ε (o ω) ∂μ) ≤
    ∫⁻ ω, ∑' e : {e // ¬P ω e}, ENNReal.ofReal (2*(N ω).conductance e.val/ε) *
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
      exact ENNReal.tsum_le_tsum fun e => mul_le_mul_right'
        (edge_reverse_conductance_bound (subNetwork (N ω) (P ω))
          (subNetwork (N ω) fun e => ¬P ω e) hε e) _

end MakWindow
