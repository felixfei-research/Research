import MakDeletionNoLoops
open MeasureTheory Filter
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer (Network vertexDelta vertexResolvent)
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]

theorem actual_expected_abs_deletion_loopless_budget (μ : Measure Ω) [IsFiniteMeasure μ] (x : Ω→V)
    (N : Ω→Network V E) (P : Ω→E→Prop) {ε : ℝ} (hε : 0<ε)
    (hm : AEStronglyMeasurable (fun ω => rootDiagonal (N ω) ε (x ω)) μ)
    (hmCut : AEStronglyMeasurable (fun ω => rootDiagonal (subNetwork (N ω) (P ω)) ε (x ω)) μ)
    (hMTP : (∫⁻ ω,∑' j,actualDeletedVertexMass N P ε ω (x ω) j ∂μ) =
      ∫⁻ ω,∑' i,actualDeletedVertexMass N P ε ω i (x ω) ∂μ)
    (δ : ℝ) (hδ : 0≤δ)
    (hcost : (∫⁻ ω,∑' e : {e // ¬P ω e}, (if (N ω).head e.val=(N ω).tail e.val then 0 else ENNReal.ofReal ((2/ε^2)*(N ω).conductance e.val)) *
      endpointShare ((N ω).head e.val) ((N ω).tail e.val) (x ω) ∂μ) ≤ ENNReal.ofReal δ) :
    |(∫ ω,rootDiagonal (subNetwork (N ω) (P ω)) ε (x ω) ∂μ) -
      ∫ ω,rootDiagonal (N ω) ε (x ω) ∂μ| ≤ δ := by
  classical
  have hN : Integrable (fun ω => rootDiagonal (N ω) ε (x ω)) μ :=
    (integrable_const (1/ε : ℝ)).mono' hm (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact rootDiagonal_norm_bound _ hε _)
  have hC : Integrable (fun ω => rootDiagonal (subNetwork (N ω) (P ω)) ε (x ω)) μ :=
    (integrable_const (1/ε : ℝ)).mono' hmCut (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact rootDiagonal_norm_bound _ hε _)
  have hpos : ∀ᵐ ω ∂μ, 0≤rootDiagonal (subNetwork (N ω) (P ω)) ε (x ω)-rootDiagonal (N ω) ε (x ω) := by
    apply Eventually.of_forall
    intro ω
    have h := (physical_resolvent_deletion (subNetwork (N ω) (P ω))
      (subNetwork (N ω) fun e => ¬P ω e) hε (vertexDelta (x ω))).1
    rw [vertex_resolvent_split (N ω) (P ω) hε] at h
    exact h
  have hsub : Integrable (fun ω => rootDiagonal (subNetwork (N ω) (P ω)) ε (x ω)-
      rootDiagonal (N ω) ε (x ω)) μ := hC.sub hN
  rw [← integral_sub hC hN,abs_of_nonneg (integral_nonneg_of_ae hpos)]
  apply (ENNReal.ofReal_le_ofReal_iff hδ).mp
  rw [ofReal_integral_eq_lintegral_ofReal hsub hpos]
  refine (actual_expected_vertex_deletion_no_loops μ x N P hε hMTP).trans ?_
  convert hcost using 4
  funext e
  congr 3 <;> ring

end MakWindow
