import RobinAmbientEmbed
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 600000
theorem zero_extend_sub (K : Region dim) (u v : BulkL2 K.carrier) :
    zeroExtendLp K (u-v)=zeroExtendLp K u-zeroExtendLp K v := by
  apply Lp.ext
  have H := (ae_eq_restrict_iff_indicator_ae_eq K.open_carrier.measurableSet).mp (Lp.coeFn_sub u v)
  filter_upwards [zero_extend_ae K (u-v),zero_extend_ae K u,zero_extend_ae K v,
    Lp.coeFn_sub (zeroExtendLp K u) (zeroExtendLp K v),H] with z h1 h2 h3 h4 h5
  rw [h1,h4,Pi.sub_apply,h2,h3,h5]
  by_cases hz:z∈K.carrier <;> simp [hz]
theorem ambient_embed_sub (D A : Region dim) (u v : BulkL2 D.carrier) :
    ambientEmbed D A (u-v)=ambientEmbed D A u-ambientEmbed D A v := by
  unfold ambientEmbed
  rw [zero_extend_sub,map_sub]
theorem ambient_embed_dist (D A : Region dim) (hDA : D.carrier⊆A.carrier) (u v : BulkL2 D.carrier) :
    dist (ambientEmbed D A u) (ambientEmbed D A v)=dist u v := by
  rw [dist_eq_norm,dist_eq_norm,←ambient_embed_sub,ambient_embed_norm D A hDA]
#print axioms zero_extend_sub
#print axioms ambient_embed_dist
end RobinFull
