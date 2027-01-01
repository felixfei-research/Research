import RobinBoundedMulLp
import RobinActualH1Core
import RobinScaleGraphOperators
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ}
structure SmoothMultiplier (dim : ℕ) where
  f : Point dim→ℝ
  diff : ContDiff ℝ 1 f
  C : ℝ
  nonneg : 0≤C
  bound : ∀ z,|f z|≤C
  gradBound : ∀ i : Fin dim, ∀ z, |bulkPartial i f z|≤C

def mulBulkMass (K : Region dim) (m : SmoothMultiplier dim) : BulkL2 K.carrier →L[ℝ] BulkL2 K.carrier :=
  robinMulCLM _ m.f m.diff.continuous.aestronglyMeasurable m.C m.nonneg (Eventually.of_forall m.bound)

def mulBulkDerivative (K : Region dim) (m : SmoothMultiplier dim) (i : Fin dim) : BulkL2 K.carrier →L[ℝ] BulkL2 K.carrier :=
  robinMulCLM _ (bulkPartial i m.f) (partial_continuous m.diff i).aestronglyMeasurable m.C m.nonneg
    (Eventually.of_forall (m.gradBound i))

def mulBulkGraph (K : Region dim) (m : SmoothMultiplier dim) :
    BulkGraph K.carrier →L[ℝ] BulkGraph K.carrier :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (((mulBulkMass K m).comp (massMap K.carrier)).prod
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dim=>BulkL2 K.carrier)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi (fun i : Fin dim=>
          ((mulBulkMass K m).comp (partialMap K.carrier i))+
          ((mulBulkDerivative K m i).comp (massMap K.carrier))))))

theorem mul_bulk_mass_map (K : Region dim) (m : SmoothMultiplier dim) (u : BulkGraph K.carrier) :
    massMap K.carrier (mulBulkGraph K m u)=mulBulkMass K m (massMap K.carrier u) := rfl

theorem mul_bulk_partial_map (K : Region dim) (m : SmoothMultiplier dim) (u : BulkGraph K.carrier) (i : Fin dim) :
    partialMap K.carrier i (mulBulkGraph K m u)=mulBulkMass K m (partialMap K.carrier i u)+
      mulBulkDerivative K m i (massMap K.carrier u) := rfl

#print axioms mul_bulk_mass_map
#print axioms mul_bulk_partial_map
end RobinFull
