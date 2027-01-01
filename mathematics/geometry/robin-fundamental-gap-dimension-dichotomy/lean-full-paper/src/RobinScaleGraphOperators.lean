import RobinMeasurePullLp
import RobinScaleSmoothTraceGradient
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 2500000

def scaleBulkPull (K : Region dim) (a : ℝ) (ha : 0<a) : BulkL2 K.carrier →L[ℝ] BulkL2 (scaledRegion K a ha).carrier :=
  measurePullCLM _ _ (fun z=>a⁻¹•z) (measurable_const_smul _) (pow_nonneg ha.le _) (scale_bulk_inverse_measure K a ha)

def scaleBulkGraph (K : Region dim) (a : ℝ) (ha : 0<a) :
    BulkGraph K.carrier →L[ℝ] BulkGraph (scaledRegion K a ha).carrier :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (((scaleBulkPull K a ha).comp (massMap K.carrier)).prod
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dim=>BulkL2 (scaledRegion K a ha).carrier)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi (fun i : Fin dim=>a⁻¹ • ((scaleBulkPull K a ha).comp (partialMap K.carrier i))))))

theorem scale_graph_mass_map (K : Region dim) (a : ℝ) (ha : 0<a) (u : BulkGraph K.carrier) :
    massMap (scaledRegion K a ha).carrier (scaleBulkGraph K a ha u) = scaleBulkPull K a ha (massMap K.carrier u) := rfl

theorem scale_graph_partial_map (K : Region dim) (a : ℝ) (ha : 0<a) (u : BulkGraph K.carrier) (i : Fin dim) :
    partialMap (scaledRegion K a ha).carrier i (scaleBulkGraph K a ha u) =
      a⁻¹ • scaleBulkPull K a ha (partialMap K.carrier i u) := rfl

theorem scale_bulk_pull_ae (K : Region dim) (a : ℝ) (ha : 0<a) (u : BulkL2 K.carrier) :
    (scaleBulkPull K a ha u : Point dim→ℝ)=ᵐ[BulkMeasure (scaledRegion K a ha).carrier]
      fun z=>u (a⁻¹•z) :=
  measure_pull_ae _ _ _ (measurable_const_smul _) (pow_nonneg ha.le _) (scale_bulk_inverse_measure K a ha) u

#print axioms scale_graph_mass_map
#print axioms scale_graph_partial_map
#print axioms scale_bulk_pull_ae
end RobinFull
