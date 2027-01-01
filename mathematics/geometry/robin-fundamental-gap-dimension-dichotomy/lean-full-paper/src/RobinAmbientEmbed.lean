import RobinZeroExtend
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology
namespace RobinFull
open EndoConnected
variable {dim : ℕ}
set_option maxHeartbeats 600000
def ambientEmbed (D A : Region dim) (u : BulkL2 D.carrier) : BulkL2 A.carrier :=
  (robinBulkRestrict A) (zeroExtendLp D u)
theorem ambient_embed_ae (D A : Region dim) (u : BulkL2 D.carrier) :
    (ambientEmbed D A u : Point dim→ℝ)=ᵐ[BulkMeasure A.carrier] D.carrier.indicator u := by
  unfold ambientEmbed
  rw [zeroExtendLp,robinBulkRestrict,endo_Lp_restrict_actual]
  exact MemLp.coeFn_toLp _
theorem ambient_embed_norm_le (D A : Region dim) (u : BulkL2 D.carrier) :
    ‖ambientEmbed D A u‖≤‖u‖ :=
  (endo_Lp_restrict_norm (show BulkMeasure A.carrier≤volume from Measure.restrict_le_self) _).trans_eq
    (zero_extend_norm D u)
theorem ambient_embed_global (D A : Region dim) (hDA : D.carrier⊆A.carrier) (u : BulkL2 D.carrier) :
    zeroExtendLp A (ambientEmbed D A u)=zeroExtendLp D u := by
  apply Lp.ext
  have H := (ae_eq_restrict_iff_indicator_ae_eq A.open_carrier.measurableSet).mp (ambient_embed_ae D A u)
  filter_upwards [zero_extend_ae A (ambientEmbed D A u),zero_extend_ae D u,H] with z h1 h2 h3
  rw [h1,h2,h3]
  by_cases hz : z∈D.carrier
  · rw [indicator_of_mem (hDA hz),indicator_of_mem hz]
  · rw [indicator_of_notMem hz]
    by_cases hzA : z∈A.carrier <;> simp [hzA,hz]
theorem ambient_embed_norm (D A : Region dim) (hDA : D.carrier⊆A.carrier) (u : BulkL2 D.carrier) :
    ‖ambientEmbed D A u‖=‖u‖ :=
  (zero_extend_norm A (ambientEmbed D A u)).symm.trans
    ((congrArg norm (ambient_embed_global D A hDA u)).trans (zero_extend_norm D u))
#print axioms ambient_embed_ae
#print axioms ambient_embed_global
#print axioms ambient_embed_norm
end RobinFull
