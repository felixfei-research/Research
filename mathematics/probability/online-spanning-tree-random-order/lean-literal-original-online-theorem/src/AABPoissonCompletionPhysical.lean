import AABPoissonCompletionLaw
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
variable {n : ℕ}
set_option maxHeartbeats 1200000

/-- The explicit cost law induced by finite iteration of fresh marked races,
with costs rescaled to the remaining physical time. -/
def poissonPhysicalCompletionCostLaw (b : ℕ) (G : SimpleGraph (Fin n)) (η : ℝ) : Measure ℝ :=
  (poissonCompletionCostLaw b G).map (fun x => x/η)

theorem poissonPhysicalCompletionCostLaw_mean {n : ℕ} (hn : 0<n) {η : ℝ} (hη : 0<η)
    {b : ℕ} {G : SimpleGraph (Fin n)} (hG : components G=b+1) :
    IsProbabilityMeasure (poissonPhysicalCompletionCostLaw b G η) ∧
      (∫ c,c ∂poissonPhysicalCompletionCostLaw b G η) = poissonCompletionExpectedCost b G η ∧
      (∫ c,c ∂poissonPhysicalCompletionCostLaw b G η) ≤ 4*(b:ℝ)/(n*η) := by
  letI := poissonCompletionCostLaw_probability hn b G hG
  have hf : Measurable (fun x : ℝ => x/η) := measurable_id.div_const _
  have hP : IsProbabilityMeasure (poissonPhysicalCompletionCostLaw b G η) :=
    Measure.isProbabilityMeasure_map hf.aemeasurable
  refine ⟨hP,?_⟩
  have E : (∫ c,c ∂poissonPhysicalCompletionCostLaw b G η) = poissonCompletionExpectedCost b G η := by
    unfold poissonPhysicalCompletionCostLaw
    change (∫ c, id c ∂(poissonCompletionCostLaw b G).map (fun x => x/η)) = _
    rw [integral_map hf.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ c : ℝ, c/η ∂poissonCompletionCostLaw b G) = _
    rw [integral_div,
      (poissonCompletionCostLaw_integral hn b G hG).2,poissonCompletionExpected_normalized b G hη]
  exact ⟨E,E.trans_le (poissonCompletionExpected_reserve_bound hn hη b G hG)⟩

theorem genuinePoissonCompletion_fresh_race {n : ℕ} (hn : 0<n) {η : ℝ} (hη : 0<η)
    {b : ℕ} {G : SimpleGraph (Fin n)} (hG : components G=b+1) (hF : G.IsAcyclic) :
    (∀ p : PhysicalCompletionPath n b G,
      (physicalCompletionFinal p).IsTree ∧
        (1-η*Real.exp (-(physicalCompletionElapsed p)) : ℝ)<1) ∧
    IsProbabilityMeasure (poissonPhysicalCompletionCostLaw b G η) ∧
    (∫ c,c ∂poissonPhysicalCompletionCostLaw b G η) ≤ 4*(b:ℝ)/(n*η) :=
  ⟨fun p => physicalCompletion_finishes_by_one hn p hG hF hη,
    (poissonPhysicalCompletionCostLaw_mean hn hη hG).1,
    (poissonPhysicalCompletionCostLaw_mean hn hη hG).2.2⟩

#print axioms genuinePoissonCompletion_fresh_race
