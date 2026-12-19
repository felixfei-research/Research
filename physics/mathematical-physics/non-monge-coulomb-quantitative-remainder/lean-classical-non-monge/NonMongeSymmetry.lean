import NonMongeBump
open MeasureTheory
open scoped ENNReal
namespace NonMongeCoulomb
variable {S : Type*} [MeasurableSpace S]

def swap₁₂ (q : Config) : Config := (q.2.1,q.1,q.2.2)
def swap₂₃ (q : Config) : Config := (q.1,q.2.2,q.2.1)
theorem mswap₁₂ : Measurable swap₁₂ := mf₂.prodMk (mf₁.prodMk mf₃)
theorem mswap₂₃ : Measurable swap₂₃ := mf₁.prodMk (mf₃.prodMk mf₂)

theorem map_law_swap₁₂ (C : Charts S) (μ : Measure S) (i j k : Fin 5) :
    (law C μ i j k).map swap₁₂ = law C μ j i k :=
  Measure.map_map mswap₁₂ (pick_measurable _ _ _ C)

theorem map_law_swap₂₃ (C : Charts S) (μ : Measure S) (i j k : Fin 5) :
    (law C μ i j k).map swap₂₃ = law C μ i k j :=
  Measure.map_map mswap₂₃ (pick_measurable _ _ _ C)

/-- Adjacent transpositions generate all three-coordinate permutations. -/
theorem optimalPlan_symmetric (C : Charts S) (μ : Measure S) :
    (optimalPlan C μ).map swap₁₂ = optimalPlan C μ ∧
      (optimalPlan C μ).map swap₂₃ = optimalPlan C μ := by
  constructor
  · simp only [optimalPlan,six,Measure.map_smul,Measure.map_add _ _ mswap₁₂,map_law_swap₁₂]
    congr 1
    abel
  · simp only [optimalPlan,six,Measure.map_smul,Measure.map_add _ _ mswap₂₃,map_law_swap₂₃]
    congr 1
    abel

#print axioms optimalPlan_symmetric
#print axioms optimalPlan_marginal₁
#print axioms optimalPlan_marginal₂
#print axioms optimalPlan_marginal₃
#print axioms no_deterministic_second
end NonMongeCoulomb
