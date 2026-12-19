import AABPoissonRegionQueries
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace AABFluid
open Classical

theorem poisson_grouped_marked_count_configuration {X I J : Type*}
    [MeasurableSpace X] [Fintype I]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (S : I→Set X) (hS : ∀ i,MeasurableSet (S i)) (hpos : ∀ i,ν (S i)≠0)
    (hd : Set.PairwiseDisjoint Set.univ S) (U : J→Set X) (hU : ∀ j,MeasurableSet (U j))
    (owner : J→I) (hsub : ∀ j,U j⊆S (owner j)) :
    (poissonRectangleLaw r ν).map (fun p j => poissonTapeCount (U j) p) =
      (Measure.pi (fun i => restrictedPoissonLaw r ν (S i))).map
        (fun p j => poissonTapeCount (U j) (p (owner j))) := by
  let μ := poissonRectangleLaw r ν
  let law (i : I) := restrictedPoissonLaw r ν (S i)
  let F (p : PoissonRectangleSample X) (j : J) := poissonTapeCount (U j) p
  let G (p : I→PoissonRectangleSample X) (j : J) := poissonTapeCount (U j) (p (owner j))
  haveI : IsProbabilityMeasure μ := poissonRectangleLaw_probability r ν
  have hF : Measurable F := measurable_pi_lambda _ fun j => poissonTapeCount_measurable _ (hU j)
  have hG : Measurable G := measurable_pi_lambda _ fun j =>
    (poissonTapeCount_measurable _ (hU j)).comp (measurable_pi_apply (owner j))
  let P (K : Finset J) : Measure (K → ℕ) := (μ.map F).map K.restrict
  haveI : ∀ K, IsFiniteMeasure (P K) := fun _ => Measure.isFiniteMeasure_map _ _
  change μ.map F = (Measure.pi law).map G
  apply IsProjectiveLimit.unique (P := P) (fun _ => rfl)
  intro K
  let e : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  let R : (Fin (Fintype.card K) → ℕ) → (K → ℕ) := fun f k => f (e.symm k)
  have hR : Measurable R := measurable_pi_lambda _ fun k => measurable_pi_apply (e.symm k)
  have hK : Measurable (K.restrict : (J → ℕ) → (K → ℕ)) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply k.val
  have hf : Measurable (fun p (j : Fin (Fintype.card K)) => F p (e j).val) :=
    measurable_pi_lambda _ fun j => (measurable_pi_apply (e j).val).comp hF
  have hg : Measurable (fun p (j : Fin (Fintype.card K)) => G p (e j).val) :=
    measurable_pi_lambda _ fun j => (measurable_pi_apply (e j).val).comp hG
  have H := poisson_grouped_marked_count_marginal r ν S hS hpos hd _
    (fun j => U (e j).val) (fun j => hU (e j).val)
    (fun j => owner (e j).val) (fun j => hsub (e j).val)
  change μ.map (fun p j => F p (e j).val) = (Measure.pi law).map (fun p j => G p (e j).val) at H
  have E := congrArg (fun m : Measure (Fin (Fintype.card K) → ℕ) => m.map R) H
  simp only [Measure.map_map hR hf, Measure.map_map hR hg] at E
  unfold P
  rw [Measure.map_map hK hG, Measure.map_map hK hF]
  have hRF : R ∘ (fun p j => F p (e j).val) = K.restrict ∘ F := by
    funext p k
    simp [R, Function.comp_def, Finset.restrict]
  have hRG : R ∘ (fun p j => G p (e j).val) = K.restrict ∘ G := by
    funext p k
    simp [R, Function.comp_def, Finset.restrict]
  rw [hRF,hRG] at E
  exact E.symm

#print axioms poisson_grouped_marked_count_configuration
end AABFluid
