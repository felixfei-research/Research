import AABPoissonCausalHistory
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace AABFluid
open Classical

/-- Full simultaneous count laws of two measurable regions, with no restriction
on the number of count queries. -/
theorem poisson_two_region_configuration_product {X J : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (S : Fin 2 → Set X) (hS : ∀ i, MeasurableSet (S i))
    (hpos : ∀ i, ν (S i) ≠ 0) (hd : Set.PairwiseDisjoint Set.univ S)
    (U : J → Set X) (hU : ∀ j,MeasurableSet (U j)) :
    (poissonRectangleLaw r ν).map
      (fun p => ((fun j => poissonTapeCount (U j ∩ S 0) p),
                 (fun j => poissonTapeCount (U j ∩ S 1) p))) =
      ((restrictedPoissonLaw r ν (S 0)).map (fun p j => poissonTapeCount (U j ∩ S 0) p)).prod
      ((restrictedPoissonLaw r ν (S 1)).map (fun p j => poissonTapeCount (U j ∩ S 1) p)) := by
  let L (i : Fin 2) := restrictedPoissonLaw r ν (S i)
  let C (i : Fin 2) (p : PoissonRectangleSample X) (j : J) := poissonTapeCount (U j ∩ S i) p
  have hC (i : Fin 2) : Measurable (C i) := measurable_pi_lambda _ fun j =>
    poissonTapeCount_measurable _ ((hU j).inter (hS i))
  let E : (Fin 2 × J → ℕ) → (J → ℕ) × (J → ℕ) :=
    fun f => ((fun j => f (0,j)), (fun j => f (1,j)))
  have he : Measurable E := (measurable_pi_lambda _ fun j => measurable_pi_apply (0,j)).prodMk
    (measurable_pi_lambda _ fun j => measurable_pi_apply (1,j))
  have H := poisson_grouped_marked_count_configuration r ν S hS hpos hd
    (fun p : Fin 2 × J => U p.2 ∩ S p.1) (fun p => (hU p.2).inter (hS p.1)) Prod.fst
    (fun _ => Set.inter_subset_right)
  change (poissonRectangleLaw r ν).map (fun p (q : Fin 2 × J) => C q.1 p q.2) =
    (Measure.pi L).map (fun p (q : Fin 2 × J) => C q.1 (p q.1) q.2) at H
  have hf : Measurable (fun (p : PoissonRectangleSample X) (q : Fin 2 × J) => C q.1 p q.2) :=
    measurable_pi_lambda _ fun q => (measurable_pi_apply q.2).comp (hC q.1)
  have hg : Measurable (fun (p : Fin 2 → PoissonRectangleSample X) (q : Fin 2 × J) =>
    C q.1 (p q.1) q.2) := measurable_pi_lambda _ fun q =>
    ((measurable_pi_apply q.2).comp (hC q.1)).comp (measurable_pi_apply q.1)
  have D := congrArg (fun μ : Measure (Fin 2 × J → ℕ) => μ.map E) H
  simp only [Measure.map_map he hf, Measure.map_map he hg] at D
  change (poissonRectangleLaw r ν).map (fun p => (C 0 p,C 1 p)) =
    ((L 0).map (C 0)).prod ((L 1).map (C 1))
  refine D.trans ?_
  haveI (i : Fin 2) : IsProbabilityMeasure (L i) := restrictedPoissonLaw_probability r ν _ (hpos i)
  rw [Measure.map_prod_map _ _ (hC 0) (hC 1)]
  rw [← (measurePreserving_piFinTwo L).map_eq,
    Measure.map_map ((hC 0).prodMap (hC 1)) (MeasurableEquiv.piFinTwo _).measurable]
  rfl

#print axioms poisson_two_region_configuration_product
end AABFluid
