import RobinAnisotropicInner
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 950000
theorem anisotropic_integral_pull (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e)
    {f : Point 2→ℝ} (hf : Measurable f) :
    (∫ z,f (anisotropicPull c L e z) ∂BulkMeasure (anisotropicRegion K c L e hL he).carrier)=
      (L*e)⁻¹*(∫ z,f z ∂BulkMeasure K.carrier) := by
  rw [←integral_map (anisotropic_pull_cont c L e).measurable.aemeasurable hf.aestronglyMeasurable,
    anisotropic_bulk_map K c L e hL he,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (mul_nonneg hL.le he.le)),smul_eq_mul]
theorem anisotropic_normalized_partial_ae (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e)
    (u : H1 K) (i : Fin 2) :
    (partialMap (anisotropicRegion K c L e hL he).carrier i (anisotropicNormalizedH1 K c L e hL he u).val : Point 2→ℝ)=ᵐ[
      BulkMeasure (anisotropicRegion K c L e hL he).carrier] fun z=>
        Real.sqrt (L*e)*anisotropicFactor L e i*partialMap K.carrier i u.val (anisotropicPull c L e z) := by
  change (Real.sqrt (L*e) • (anisotropicFactor L e i • anisotropicBulkPull K c L e hL he (partialMap K.carrier i u.val)):BulkL2 _) =ᵐ[_] _
  filter_upwards [Lp.coeFn_smul (Real.sqrt (L*e)) (anisotropicFactor L e i • anisotropicBulkPull K c L e hL he (partialMap K.carrier i u.val)),
    Lp.coeFn_smul (anisotropicFactor L e i) (anisotropicBulkPull K c L e hL he (partialMap K.carrier i u.val)),
    anisotropic_bulk_pull_ae K c L e hL he (partialMap K.carrier i u.val)] with z hz h1 hu
  rw [hz,Pi.smul_apply,smul_eq_mul,h1,Pi.smul_apply,smul_eq_mul,hu]
  ring
#print axioms anisotropic_integral_pull
#print axioms anisotropic_normalized_partial_ae
end RobinFull
