import RobinVariableMassStrong
import RobinWeakH1Equivalence
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 600000
def ambientGraph (D A : Region dim) (u : H1 D) : BulkGraph A.carrier :=
  graphTuple A (ambientEmbed D A (massMap D.carrier u.val)) (fun i=>ambientEmbed D A (partialMap D.carrier i u.val))
theorem ambient_graph_mass (D A : Region dim) (u : H1 D) :
    massMap A.carrier (ambientGraph D A u)=ambientEmbed D A (massMap D.carrier u.val) := rfl
theorem ambient_graph_partial (D A : Region dim) (u : H1 D) (i : Fin dim) :
    partialMap A.carrier i (ambientGraph D A u)=ambientEmbed D A (partialMap D.carrier i u.val) := rfl
theorem ambient_graph_norm (D A : Region dim) (hDA : D.carrier⊆A.carrier) (u : H1 D) :
    ‖ambientGraph D A u‖=‖u‖ := by
  have H := bulk_graph_norm_sq A.carrier (ambientGraph D A u)
  rw [ambient_graph_mass,ambient_embed_norm D A hDA] at H
  simp_rw [ambient_graph_partial,ambient_embed_norm D A hDA] at H
  have H' := bulk_graph_norm_sq D.carrier u.val
  have he : ‖ambientGraph D A u‖^2=‖u‖^2 := H.trans H'.symm
  nlinarith [norm_nonneg (ambientGraph D A u),norm_nonneg u]
#print axioms ambient_graph_mass
#print axioms ambient_graph_partial
#print axioms ambient_graph_norm
end RobinFull
