import RobinJointVariableGraph
import RobinAmbientEmbedLinear
noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 800000
theorem zero_extend_add (K : Region dim) (u v : BulkL2 K.carrier) :
    zeroExtendLp K (u+v)=zeroExtendLp K u+zeroExtendLp K v := by
  apply Lp.ext
  have H := (ae_eq_restrict_iff_indicator_ae_eq K.open_carrier.measurableSet).mp (Lp.coeFn_add u v)
  filter_upwards [zero_extend_ae K (u+v),zero_extend_ae K u,zero_extend_ae K v,
    Lp.coeFn_add (zeroExtendLp K u) (zeroExtendLp K v),H] with z h1 h2 h3 h4 h5
  rw [h1,h4,Pi.add_apply,h2,h3,h5]
  by_cases hz:z∈K.carrier <;> simp [hz]
theorem zero_extend_smul (K : Region dim) (a : ℝ) (u : BulkL2 K.carrier) :
    zeroExtendLp K (a•u)=a•zeroExtendLp K u := by
  apply Lp.ext
  have H := (ae_eq_restrict_iff_indicator_ae_eq K.open_carrier.measurableSet).mp (Lp.coeFn_smul a u)
  filter_upwards [zero_extend_ae K (a•u),zero_extend_ae K u,Lp.coeFn_smul a (zeroExtendLp K u),H] with z h1 h2 h3 h4
  rw [h1,h3,Pi.smul_apply,h2,h4]
  by_cases hz:z∈K.carrier <;> simp [hz]
def ambientEmbedLinear (D A : Region dim) : BulkL2 D.carrier→ₗ[ℝ]BulkL2 A.carrier where
  toFun := ambientEmbed D A
  map_add' u v := by unfold ambientEmbed; rw [zero_extend_add,map_add]
  map_smul' a u := by unfold ambientEmbed; rw [zero_extend_smul,map_smul]; rfl
theorem bulk_graph_ext (K : Region dim) {u v : BulkGraph K.carrier}
    (hm : massMap K.carrier u=massMap K.carrier v)
    (hg : ∀ i,partialMap K.carrier i u=partialMap K.carrier i v) : u=v := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  apply Prod.ext
  · exact hm
  · apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dim=>BulkL2 K.carrier)).injective
    exact funext hg

def ambientGraphLinear (D A : Region dim) : H1 D→ₗ[ℝ]BulkGraph A.carrier where
  toFun := ambientGraph D A
  map_add' u v := by
    apply bulk_graph_ext A
    · simp only [ambient_graph_mass,map_add,Submodule.coe_add]
      exact (ambientEmbedLinear D A).map_add _ _
    · intro i
      simp only [ambient_graph_partial,map_add,Submodule.coe_add]
      exact (ambientEmbedLinear D A).map_add _ _
  map_smul' a u := by
    apply bulk_graph_ext A
    · simp only [ambient_graph_mass,map_smul,Submodule.coe_smul,RingHom.id_apply]
      exact (ambientEmbedLinear D A).map_smul _ _
    · intro i
      simp only [ambient_graph_partial,map_smul,Submodule.coe_smul,RingHom.id_apply]
      exact (ambientEmbedLinear D A).map_smul _ _
#print axioms zero_extend_add
#print axioms zero_extend_smul
#print axioms bulk_graph_ext
#print axioms ambientGraphLinear
end RobinFull
