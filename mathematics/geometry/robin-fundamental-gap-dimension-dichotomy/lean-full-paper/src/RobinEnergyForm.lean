import RobinTraceCompact

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000

def robinEnergyEmbedding (K : CenteredRegion dim) (β : ℝ) : H1 K.region →L[ℝ] TraceGraph K :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((H1 K.region).subtypeL.prod (Real.sqrt β • H1Trace K))

theorem robinEnergy_bulk (K : CenteredRegion dim) (β : ℝ) (u : H1 K.region) :
    tracePhysical K (robinEnergyEmbedding K β u) = u.val := rfl

theorem robinEnergy_trace (K : CenteredRegion dim) (β : ℝ) (u : H1 K.region) :
    traceValueMap K (robinEnergyEmbedding K β u) = Real.sqrt β • H1Trace K u := rfl

theorem robinEnergy_norm (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β) (u : H1 K.region) :
    ‖robinEnergyEmbedding K β u‖^2 =
      ‖H1Mass K.region u‖^2 + (∑ i : Fin dim, ‖partialMap K.region.carrier i u.val‖^2) +
        β*‖H1Trace K u‖^2 := by
  rw [trace_graph_norm_sq,robinEnergy_bulk,robinEnergy_trace,bulk_graph_norm_sq,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hβ]
  rfl

theorem robinEnergy_antilip (K : CenteredRegion dim) (β : ℝ) : AntilipschitzWith 1 (robinEnergyEmbedding K β) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro u v
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,←map_sub]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [trace_graph_norm_sq,robinEnergy_bulk]
  change ‖(u-v).val‖^2≤_
  linarith [sq_nonneg ‖traceValueMap K (robinEnergyEmbedding K β (u-v))‖]

def RobinEnergySpace (K : CenteredRegion dim) (β : ℝ) : Submodule ℝ (TraceGraph K) :=
  LinearMap.range (robinEnergyEmbedding K β).toLinearMap

instance (K : CenteredRegion dim) (β : ℝ) : CompleteSpace (RobinEnergySpace K β) :=
  ((robinEnergy_antilip K β).isClosed_range (robinEnergyEmbedding K β).uniformContinuous).completeSpace_coe

def robinEnergyEquiv (K : CenteredRegion dim) (β : ℝ) : H1 K.region ≃L[ℝ] RobinEnergySpace K β := by
  let J := (robinEnergyEmbedding K β).codRestrict (RobinEnergySpace K β) (by intro u; exact ⟨u,rfl⟩)
  apply ContinuousLinearEquiv.ofBijective J
  · apply LinearMap.ker_eq_bot.mpr
    intro u v h
    exact (robinEnergy_antilip K β).injective (congrArg Subtype.val h)
  · apply LinearMap.range_eq_top.mpr
    intro u
    obtain ⟨v,hv⟩:=u.property
    exact ⟨v,Subtype.ext hv⟩

def robinEnergyMass (K : CenteredRegion dim) (β : ℝ) : RobinEnergySpace K β →L[ℝ] BulkL2 K.region.carrier :=
  (H1Mass K.region).comp (robinEnergyEquiv K β).symm.toContinuousLinearMap

#print axioms robinEnergy_norm
#print axioms robinEnergy_antilip
#print axioms robinEnergyEquiv
end RobinFull
