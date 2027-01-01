import RobinDirichletSign
import RobinEigenPrefixFirst
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
set_option maxHeartbeats 900000
theorem robin_planar_dirichlet_actual_gap (K : CenteredRegion 2) :
    0<robinDirichletEigenvalue K 1-robinDirichletEigenvalue K 0 := by
  let P:=robinDirichletPrefix K 1
  let Q:=robinDirichletPrefix K 2
  have h:=prefix_top_unique (H:=robinDirichletSpace K) (F:=BulkL2 K.region.carrier) (robinDirichletMass K) P Q
  have hQ:=robin_dirichlet_prefix_gap K Q
  change 0<(Q.μ 1)⁻¹-1-((P.μ 0)⁻¹-1)
  rw [h]
  have H:=(inv_lt_inv₀ (Q.pos 0) (Q.pos 1)).2 hQ
  linarith
#print axioms robin_planar_dirichlet_actual_gap
end RobinFull
