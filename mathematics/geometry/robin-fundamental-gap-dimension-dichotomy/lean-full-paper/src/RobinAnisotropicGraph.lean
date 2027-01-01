import RobinAnisotropicMeasure
import RobinScaleGraphOperators
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
theorem anisotropic_bulk_map (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e) :
    Measure.map (anisotropicPull c L e) (BulkMeasure (anisotropicRegion K c L e hL he).carrier)=
      ENNReal.ofReal (L*e)⁻¹ • BulkMeasure K.carrier := by
  change Measure.map (anisotropicPull c L e) ((volume:Measure (Point 2)).restrict (anisotropicPull c L e ⁻¹' K.carrier))=_
  rw [←Measure.restrict_map (anisotropic_pull_cont c L e).measurable K.open_carrier.measurableSet,
    anisotropic_pull_volume c L e hL he,Measure.restrict_smul]
def anisotropicBulkPull (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e) :
    BulkL2 K.carrier→L[ℝ]BulkL2 (anisotropicRegion K c L e hL he).carrier :=
  measurePullCLM _ _ (anisotropicPull c L e) (anisotropic_pull_cont c L e).measurable
    (inv_nonneg.mpr (mul_nonneg hL.le he.le)) (anisotropic_bulk_map K c L e hL he)
def anisotropicFactor (L e : ℝ) (i : Fin 2) : ℝ := if i=0 then L else e
def anisotropicBulkGraph (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e) :
    BulkGraph K.carrier→L[ℝ]BulkGraph (anisotropicRegion K c L e hL he).carrier :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (((anisotropicBulkPull K c L e hL he).comp (massMap K.carrier)).prod
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2=>BulkL2 (anisotropicRegion K c L e hL he).carrier)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi (fun i : Fin 2=>anisotropicFactor L e i •
          ((anisotropicBulkPull K c L e hL he).comp (partialMap K.carrier i))))))
theorem anisotropic_graph_mass_map (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e) (u : BulkGraph K.carrier) :
    massMap (anisotropicRegion K c L e hL he).carrier (anisotropicBulkGraph K c L e hL he u)=
      anisotropicBulkPull K c L e hL he (massMap K.carrier u) := rfl
theorem anisotropic_graph_partial_map (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e) (u : BulkGraph K.carrier) (i : Fin 2) :
    partialMap (anisotropicRegion K c L e hL he).carrier i (anisotropicBulkGraph K c L e hL he u)=
      anisotropicFactor L e i • anisotropicBulkPull K c L e hL he (partialMap K.carrier i u) := rfl
theorem anisotropic_bulk_pull_ae (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e) (u : BulkL2 K.carrier) :
    (anisotropicBulkPull K c L e hL he u : Point 2→ℝ)=ᵐ[BulkMeasure (anisotropicRegion K c L e hL he).carrier]
      fun z=>u (anisotropicPull c L e z) :=
  measure_pull_ae _ _ _ (anisotropic_pull_cont c L e).measurable (inv_nonneg.mpr (mul_nonneg hL.le he.le)) (anisotropic_bulk_map K c L e hL he) u
theorem anisotropic_bulk_pull_sq (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e) (u : BulkL2 K.carrier) :
    ‖anisotropicBulkPull K c L e hL he u‖^2=(L*e)⁻¹*‖u‖^2 :=
  measure_pull_norm_sq _ _ _ (anisotropic_pull_cont c L e).measurable (inv_nonneg.mpr (mul_nonneg hL.le he.le)) (anisotropic_bulk_map K c L e hL he) u
#print axioms anisotropic_bulk_map
#print axioms anisotropic_graph_mass_map
#print axioms anisotropic_graph_partial_map
#print axioms anisotropic_bulk_pull_ae
#print axioms anisotropic_bulk_pull_sq
end RobinFull
