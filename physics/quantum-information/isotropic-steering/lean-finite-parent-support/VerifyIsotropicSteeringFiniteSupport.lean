import IsotropicSteeringRankOneCriterion

#print axioms IsotropicBorel.finiteMomentRange_compact
#print axioms IsotropicBorel.finiteMomentRange_convex
#print axioms IsotropicBorel.finite_measurable_argmax
#print axioms IsotropicBorel.finite_parent_support_iff
#print axioms IsotropicBorel.actual_finite_parent_Hermitian_support_iff
#print axioms IsotropicBorel.isotropic_rank_one_parent_support_iff

example (μ : MeasureTheory.Measure (IsotropicBorel.PureRays (Fin 3)))
    [MeasureTheory.IsProbabilityMeasure μ] (T : Fin 2 → IsotropicBorel.RayMatrix (Fin 3))
    (hT : ∀ q,IsotropicBorel.RayHermitian (T q)) :=
  IsotropicBorel.actual_finite_parent_Hermitian_support_iff μ T hT
