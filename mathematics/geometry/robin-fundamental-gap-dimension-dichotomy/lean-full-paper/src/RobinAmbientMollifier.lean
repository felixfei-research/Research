import RobinAmbientCut
import RobinGraphMollifyGap
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 800000
theorem ambient_embed_indicator (D A : Region dim) (hDA : D.carrier⊆A.carrier) (u : BulkL2 D.carrier) :
    A.carrier.indicator (ambientEmbed D A u : Point dim→ℝ)=ᵐ[volume] D.carrier.indicator u := by
  exact (zero_extend_ae A (ambientEmbed D A u)).symm.trans
    ((show (zeroExtendLp A (ambientEmbed D A u):Point dim→ℝ)=ᵐ[volume]zeroExtendLp D u by
      rw [ambient_embed_global D A hDA u]).trans (zero_extend_ae D u))

theorem ambient_mollFun_eq (D A : Region dim) (hDA : D.carrier⊆A.carrier)
    (ε : ℝ) (hε : 0<ε) (u : BulkL2 D.carrier) :
    robinMollFun A ε hε (ambientEmbed D A u)=robinMollFun D ε hε u := by
  funext x
  unfold robinMollFun
  rw [robin_mollify_reverse,robin_mollify_reverse]
  apply integral_congr_ae
  filter_upwards [ambient_embed_indicator D A hDA u] with z hz
  rw [hz]
#print axioms ambient_embed_indicator
#print axioms ambient_mollFun_eq
end RobinFull
